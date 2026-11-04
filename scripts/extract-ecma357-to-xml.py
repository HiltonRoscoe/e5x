#!/usr/bin/env python3
from __future__ import annotations

import re
import sys
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Any
from xml.sax.saxutils import escape

import fitz


def xml_escape(value: str) -> str:
    return escape(value, {'"': '&quot;', "'": '&apos;'})


def int_color_to_hex(color: int | None) -> str | None:
    if color is None:
        return None
    color = int(color) & 0xFFFFFF
    return f'#{color:06x}'


def float_rgb_to_hex(rgb: tuple[float, float, float] | list[float] | None) -> str | None:
    if not rgb:
        return None
    r, g, b = rgb
    return f'#{int(round(r * 255)):02x}{int(round(g * 255)):02x}{int(round(b * 255)):02x}'


def is_boilerplate_line(text: str) -> bool:
    t = text.strip()
    if not t:
        return True
    if re.match(r'^ECMA-357\b', t):
        return True
    if re.match(r'^\d+\s*$', t):
        return True
    if re.match(r'^-\s*[ivxlcdm]+\s*-$', t, re.IGNORECASE):
        return True
    if re.match(r'^\(?E4X\)? Specification$', t):
        return True
    if re.match(r'^(Table of contents|Brief History)\b', t, re.IGNORECASE):
        return True
    return False


def detect_heading(text: str, font_size: float) -> dict[str, Any] | None:
    t = text.strip()
    clause = re.match(r'^(\d+(?:\.\d+)*)\s+(.+)$', t)
    if clause and font_size >= 11.5:
        number = clause.group(1)
        title = clause.group(2).strip()
        return {'number': number, 'title': title, 'level': len(number.split('.'))}

    if re.match(r'^(Annex\s+[A-Z]|Bibliography|Index)\b', t) and font_size >= 11.5:
        return {'number': '', 'title': t, 'level': 1}

    return None


def overlap_area(a: fitz.Rect, b: fitz.Rect) -> float:
    i = a & b
    if i.is_empty:
        return 0.0
    return max(0.0, i.width) * max(0.0, i.height)


def infer_background(span_rect: fitz.Rect, backgrounds: list[dict[str, Any]]) -> str | None:
    span_area = max(0.001, span_rect.width * span_rect.height)
    best: tuple[float, str] | None = None

    for bg in backgrounds:
        bg_rect: fitz.Rect = bg['rect']
        ov = overlap_area(span_rect, bg_rect)
        if ov <= 0:
            continue
        ratio = ov / span_area
        if ratio < 0.6:
            continue
        color = bg['fill']
        if color is None:
            continue
        if best is None or ratio > best[0]:
            best = (ratio, color)

    return best[1] if best else None


@dataclass
class Section:
    id: str
    number: str
    title: str
    level: int
    page: int
    line: int
    paragraphs: list[dict[str, Any]]
    children: list['Section']


def run_to_xml(run: dict[str, Any], indent: str) -> str:
    attrs = []
    for key in ('bold', 'italic', 'color', 'bg-color', 'font', 'size'):
        if key in run and run[key] not in (None, '', False):
            value = run[key]
            if isinstance(value, bool):
                value = 'true' if value else 'false'
            attrs.append(f'{key}="{xml_escape(str(value))}"')
    attr_text = f" {' '.join(attrs)}" if attrs else ''
    return f'{indent}<run{attr_text}>{xml_escape(run["text"])}</run>\n'


def paragraph_to_xml(p: dict[str, Any], indent: str) -> str:
    xml = f'{indent}<p page="{p["page"]}" line="{p["line"]}">\n'
    for run in p['runs']:
        if run['text']:
            xml += run_to_xml(run, indent + '  ')
    xml += f'{indent}</p>\n'
    return xml


def section_to_xml(section: Section, indent: str = '    ') -> str:
    attrs = [
        f'id="{xml_escape(section.id)}"',
        f'level="{section.level}"',
        f'title="{xml_escape(section.title)}"',
        f'page="{section.page}"',
        f'line="{section.line}"',
    ]
    if section.number:
        attrs.append(f'number="{xml_escape(section.number)}"')
    xml = f'{indent}<section {" ".join(attrs)}>\n'
    for p in section.paragraphs:
        xml += paragraph_to_xml(p, indent + '  ')
    for child in section.children:
        xml += section_to_xml(child, indent + '  ')
    xml += f'{indent}</section>\n'
    return xml


def extract(pdf_path: Path, output_path: Path) -> None:
    doc = fitz.open(pdf_path)
    root = Section(
        id='root',
        number='',
        title='root',
        level=0,
        page=0,
        line=0,
        paragraphs=[],
        children=[],
    )
    stack: list[Section] = [root]
    front_matter: list[dict[str, Any]] = []
    section_counter = 0
    started = False

    for page_index, page in enumerate(doc, start=1):
        drawings = page.get_drawings()
        backgrounds: list[dict[str, Any]] = []
        for dr in drawings:
            fill = float_rgb_to_hex(dr.get('fill'))
            rect = dr.get('rect')
            if not fill or rect is None:
                continue
            if rect.width < 20 or rect.height < 2:
                continue
            backgrounds.append({'rect': rect, 'fill': fill})

        data = page.get_text('dict')
        lines: list[dict[str, Any]] = []
        line_number = 0
        for block in data.get('blocks', []):
            if block.get('type') != 0:
                continue
            for line in block.get('lines', []):
                line_number += 1
                runs: list[dict[str, Any]] = []
                max_size = 0.0
                for span in line.get('spans', []):
                    text = span.get('text', '')
                    if text == '':
                        continue
                    font = span.get('font', '')
                    flags = int(span.get('flags', 0))
                    size = float(span.get('size', 0.0))
                    color = int_color_to_hex(span.get('color'))
                    bbox_vals = span.get('bbox')
                    bg_color = None
                    if bbox_vals:
                        bg_color = infer_background(fitz.Rect(bbox_vals), backgrounds)

                    bold = bool(flags & 16) or ('bold' in font.lower())
                    italic = bool(flags & 2) or ('italic' in font.lower()) or ('oblique' in font.lower())
                    run = {
                        'text': text.replace('\xa0', ' '),
                        'bold': bold,
                        'italic': italic,
                        'color': color,
                        'bg-color': bg_color,
                        'font': font,
                        'size': f'{size:.2f}',
                    }
                    runs.append(run)
                    max_size = max(max_size, size)

                line_text = ''.join(r['text'] for r in runs).replace('\u00ad', '')
                if not line_text.strip():
                    continue

                lines.append({
                    'line_number': line_number,
                    'text': line_text,
                    'font_size': max_size,
                    'runs': runs,
                })

        for line in lines:
            text = line['text'].strip()
            if is_boilerplate_line(text):
                continue

            heading = detect_heading(text, line['font_size'])
            if not started:
                if heading and heading['number'] == '1' and heading['title'] == 'Scope':
                    started = True
                else:
                    front_matter.append({
                        'page': page_index,
                        'line': line['line_number'],
                        'runs': line['runs'],
                    })
                    continue

            if heading:
                while len(stack) > 1 and stack[-1].level >= heading['level']:
                    stack.pop()

                if heading['number']:
                    section_id = f"sec-{heading['number'].replace('.', '-')}"
                else:
                    slug = re.sub(r'[^a-z0-9]+', '-', heading['title'].lower()).strip('-')
                    section_counter += 1
                    section_id = f'sec-{slug}-{section_counter}'

                section = Section(
                    id=section_id,
                    number=heading['number'],
                    title=heading['title'],
                    level=heading['level'],
                    page=page_index,
                    line=line['line_number'],
                    paragraphs=[],
                    children=[],
                )
                stack[-1].children.append(section)
                stack.append(section)
                continue

            para = {
                'page': page_index,
                'line': line['line_number'],
                'runs': line['runs'],
            }
            if stack[-1] is root:
                front_matter.append(para)
            else:
                stack[-1].paragraphs.append(para)

    xml = '<?xml version="1.0" encoding="UTF-8"?>\n'
    xml += f'<ecma357-extract source="{xml_escape(str(pdf_path.resolve()))}" extracted-at="{datetime.now(timezone.utc).isoformat()}">\n'
    xml += '  <front-matter>\n'
    for p in front_matter:
        xml += paragraph_to_xml(p, '    ')
    xml += '  </front-matter>\n'
    xml += '  <sections>\n'
    for section in root.children:
        xml += section_to_xml(section)
    xml += '  </sections>\n'
    xml += '</ecma357-extract>\n'

    output_path.write_text(xml, encoding='utf-8')


def main() -> int:
    if len(sys.argv) != 3:
        print('Usage: python3 scripts/extract-ecma357-to-xml.py <input-pdf> <output-xml>', file=sys.stderr)
        return 1
    input_pdf = Path(sys.argv[1]).resolve()
    output_xml = Path(sys.argv[2]).resolve()
    extract(input_pdf, output_xml)
    print(f'Wrote structured XML to {output_xml}')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
