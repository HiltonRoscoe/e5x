#!/usr/bin/env node
import fs from 'node:fs/promises';
import path from 'node:path';
import * as pdfjsLib from 'pdfjs-dist/legacy/build/pdf.mjs';

function escapeXml(value) {
  return String(value)
    .replaceAll('&', '&amp;')
    .replaceAll('<', '&lt;')
    .replaceAll('>', '&gt;')
    .replaceAll('"', '&quot;')
    .replaceAll("'", '&apos;');
}

function isBoilerplateLine(text) {
  if (!text) {
    return true;
  }
  if (/^ECMA-357\b/.test(text)) {
    return true;
  }
  if (/^\d+\s*$/.test(text)) {
    return true;
  }
  if (/^-\s*[ivxlcdm]+\s*-$/i.test(text)) {
    return true;
  }
  if (/^\(?E4X\)? Specification$/.test(text)) {
    return true;
  }
  if (/^(Table of contents|Brief History)\b/i.test(text)) {
    return true;
  }
  return false;
}

function detectHeading(text, fontSize) {
  const clause = /^(\d+(?:\.\d+)*)\s+(.+)$/.exec(text);
  if (clause && fontSize >= 12) {
    const number = clause[1];
    const title = clause[2].trim();
    const level = number.split('.').length;
    return { number, title, level };
  }

  if (/^(Annex\s+[A-Z]|Bibliography|Index)\b/.test(text) && fontSize >= 12) {
    return { number: '', title: text.trim(), level: 1 };
  }

  return null;
}

function lineFromItems(items) {
  const sorted = [...items].sort((a, b) => a.transform[4] - b.transform[4]);
  let text = '';
  for (const item of sorted) {
    const chunk = item.str || '';
    if (!chunk) {
      continue;
    }
    if (!text) {
      text = chunk;
      continue;
    }
    if (/^[,.;:!?)}\]]/.test(chunk)) {
      text += chunk;
    } else if (/[({\[]$/.test(text)) {
      text += chunk;
    } else {
      text += ` ${chunk}`;
    }
  }
  text = text.replace(/\s+/g, ' ').trim();
  const fontSize = sorted.reduce((max, item) => {
    const size = Math.abs(item.transform[0] || 0);
    return size > max ? size : max;
  }, 0);
  return { text, fontSize };
}

function sectionsXml(section, indent = '    ') {
  const attrs = [
    `id="${escapeXml(section.id)}"`,
    `level="${section.level}"`,
    `title="${escapeXml(section.title)}"`,
    `page="${section.page}"`,
    `line="${section.line}"`
  ];
  if (section.number) {
    attrs.push(`number="${escapeXml(section.number)}"`);
  }
  let xml = `${indent}<section ${attrs.join(' ')}>\n`;
  for (const p of section.paragraphs) {
    xml += `${indent}  <p page="${p.page}" line="${p.line}">${escapeXml(p.text)}</p>\n`;
  }
  for (const child of section.children) {
    xml += sectionsXml(child, `${indent}  `);
  }
  xml += `${indent}</section>\n`;
  return xml;
}

async function extract(pdfPath, outputPath) {
  const pdfData = await fs.readFile(pdfPath);
  const standardFontDataUrl = `${path.resolve('node_modules/pdfjs-dist/standard_fonts')}/`;

  const pdf = await pdfjsLib
    .getDocument({
      data: new Uint8Array(pdfData),
      disableWorker: true,
      standardFontDataUrl,
      useSystemFonts: true
    })
    .promise;

  const root = { level: 0, children: [] };
  const stack = [root];
  const frontMatter = [];
  let sectionCounter = 0;
  let started = false;

  for (let pageNumber = 1; pageNumber <= pdf.numPages; pageNumber += 1) {
    const page = await pdf.getPage(pageNumber);
    const textContent = await page.getTextContent();

    const lineMap = new Map();
    for (const item of textContent.items) {
      const y = Math.round(item.transform[5] * 2) / 2;
      if (!lineMap.has(y)) {
        lineMap.set(y, []);
      }
      lineMap.get(y).push(item);
    }

    const lines = [...lineMap.entries()]
      .sort((a, b) => b[0] - a[0])
      .map(([_, items], index) => ({ ...lineFromItems(items), lineNumber: index + 1 }))
      .filter((line) => line.text);

    for (const line of lines) {
      if (isBoilerplateLine(line.text)) {
        continue;
      }
      const heading = detectHeading(line.text, line.fontSize);
      if (!started) {
        if (heading && heading.number === '1' && heading.title === 'Scope') {
          started = true;
        } else {
          frontMatter.push({ text: line.text, page: pageNumber, line: line.lineNumber });
          continue;
        }
      }
      if (heading) {
        while (stack.length > 1 && stack[stack.length - 1].level >= heading.level) {
          stack.pop();
        }
        const idBase = heading.number
          ? `sec-${heading.number.replaceAll('.', '-')}`
          : `sec-${heading.title.toLowerCase().replaceAll(/[^a-z0-9]+/g, '-').replaceAll(/^-|-$/g, '')}`;
        const section = {
          id: heading.number ? idBase : `${idBase}-${++sectionCounter}`,
          number: heading.number,
          title: heading.title,
          level: heading.level,
          page: pageNumber,
          line: line.lineNumber,
          paragraphs: [],
          children: []
        };
        stack[stack.length - 1].children.push(section);
        stack.push(section);
        continue;
      }

      const currentSection = stack[stack.length - 1];
      const para = { text: line.text, page: pageNumber, line: line.lineNumber };
      if (currentSection === root) {
        frontMatter.push(para);
      } else {
        currentSection.paragraphs.push(para);
      }
    }
  }

  let xml = '<?xml version="1.0" encoding="UTF-8"?>\n';
  xml += `<ecma357-extract source="${escapeXml(pdfPath)}" extracted-at="${new Date().toISOString()}">\n`;
  xml += '  <front-matter>\n';
  for (const p of frontMatter) {
    xml += `    <p page="${p.page}" line="${p.line}">${escapeXml(p.text)}</p>\n`;
  }
  xml += '  </front-matter>\n';
  xml += '  <sections>\n';
  for (const section of root.children) {
    xml += sectionsXml(section);
  }
  xml += '  </sections>\n';
  xml += '</ecma357-extract>\n';

  await fs.writeFile(outputPath, xml, 'utf8');
}

async function main() {
  const [, , inputArg, outputArg] = process.argv;
  if (!inputArg || !outputArg) {
    console.error('Usage: node scripts/extract-ecma357-to-xml.mjs <input-pdf> <output-xml>');
    process.exit(1);
  }
  try {
    await extract(path.resolve(inputArg), path.resolve(outputArg));
    console.log(`Wrote structured XML to ${outputArg}`);
  } catch (error) {
    console.error(error instanceof Error ? error.message : error);
    process.exit(1);
  }
}

await main();
