"""Source-indexed dispositions for MF8's prioritized inputs, without sealed cases."""
import json, pathlib, re
W = pathlib.Path(__file__).resolve().parent
C = W.parent
L = C.parent
G = L.parent
owners = {}
groups = {
    'W1': 'US CA',
    'W2': 'UK BE DE NL PL LU FR IE CH LI CY MT PT ES DK NO SE AT CZ SK FI HU RO BG IT GR',
    'W3': 'BR MX AR CO PE CL UY PY',
    'W4': 'AU NZ JP KR IL ZA IN CN HK CN-HK SG MY TH TW VN ID PH',
    'W5': 'ST BJ BF CI ML NE SN TG CM CG GA CD ZM TZ GH KE',
}
for owner, codes in groups.items():
    for cc in codes.split(): owners[cc] = owner

rows = []
source = G / 'ft2/MODEL_ERRORS.md'
for part in re.split(r'^### ', source.read_text(), flags=re.M)[1:]:
    title, _, body = part.partition('\n')
    cc = title.split(':', 1)[0]
    verdict = re.search(r'Verdict: \*\*(.*?)\*\*', body)
    classification = verdict.group(1).rstrip('.') if verdict else 'open'
    owner = owners.get(cc, 'unassigned')
    disposition = 'Handed off in HANDOFF.md; no package-owned source edits' if owner != 'unassigned' else 'Open: dated official sources or required input facts not established; retain explicit coverage limits'
    rows.append({'source': 'ft2/MODEL_ERRORS.md', 'item': title, 'country': cc, 'classification': classification, 'owner': owner, 'disposition': disposition})

for line in (G / 'ft2/REGRESSIONS.md').read_text().splitlines():
    if line.startswith('## Dev case details'): break
    if not line.startswith('| ') or ' / ' not in line: continue
    cells = [x.strip() for x in line.strip('|').split('|')]
    title = cells[0]
    if len(cells) != 6: continue
    parts = title.split(' / ')
    cc = parts[1]
    owner = owners.get(cc, 'unassigned')
    rows.append({'source': 'ft2/REGRESSIONS.md', 'item': title, 'country': cc, 'classification': cells[4], 'owner': owner,
                 'disposition': ('Handed off; US central/state defect reproduced on current executable' if cc == 'US' and cells[4] == 'Model error' else
                                 'Scope/period/coverage adjudication in HANDOFF.md; no unsupported rate restoration')})

for line in (C / 'MF7/OPEN.md').read_text().splitlines():
    if not line.startswith('| ') or line.startswith('| Source/'): continue
    cells = [x.strip() for x in line.strip('|').split('|')]
    if len(cells) != 2: continue
    title, detail = cells
    country_codes = [x for x in re.findall(r'\b[A-Z]{2}(?:-[A-Z]{2})?\b', title) if x in owners or x in ['PK', 'SI', 'AL', 'GW', 'HR', 'JE', 'TR']]
    owning = sorted({owners[c] for c in country_codes if c in owners})
    if any(s in title for s in ['trust', 'transparent assets', 'estates']): owning.append('W6')
    disposition = 'Handed off to ' + ', '.join(owning) if owning else 'Open: source, factual-history or shared-schema prerequisite; see HANDOFF.md'
    if 'AJ2 TR' in title:
        disposition = 'Native participation rate and minimum base fixed (2 cycles); shared shareGain path remains W7 handoff'
        owning = ['MF8', 'W7']
    if 'NV5 PK' in title:
        disposition = 'Current source checked: missing/invalid transferor already incomplete; ITO91 highest-taxable-income rule concerns business income, not this asset income. Remaining exemptions require facts.'
    rows.append({'source': 'cover/MF7/OPEN.md', 'item': title, 'country': ','.join(country_codes), 'classification': 'open or bounded coverage', 'owner': ','.join(owning) or 'unassigned', 'disposition': disposition, 'original_detail': detail})

mf6 = [
    ('Pensions', 'W2/W3/W4/W5/W7 + unassigned', 'AR/UY existing fixes retained. Remaining taxable/exempt/basis categories and pension record routing need facts and shared schema; changes/pensions.md read.'),
    ('ST dated model and records', 'W5', 'Handed off; single-year entry point requires explicit dated dispatch.'),
    ('BE/FR self-employed contributions', 'W2', 'Handed off; dated bases/rates still open.'),
    ('Unlisted-share gains', 'country packages + unassigned', 'Broad uncompleted scope; no universal presumed rate added.'),
    ('OHADA business/rental', 'W5', 'Handed off with country-specific statute requirement.'),
    ('DE gift tax', 'W2', 'Handed off; no shared inheritance default changed.'),
    ('NZ hours eligibility', 'W4', 'MF7 subsequently implemented hours/weeks; variable earnings history remains.'),
    ('AU contribution offset ceiling', 'W4', 'Handed off; balance/cap facts remain.'),
    ('FR 2026 AT/MP source confirmation', 'W2', 'Open official operative-text confirmation; no guessed correction.'),
    ('IE WFP thresholds', 'W2', 'Superseded warning: MF6 already fixed 2026 thresholds; claim-date assumptions remain.'),
    ('SE unsecured interest and property ceiling', 'W2/W7', 'Handed off; secured/unsecured facts required.'),
    ('NO wider valuations', 'W2', 'MF7 limited debt correction retained; broader valuations/separate owners open.'),
]
for title, owner, detail in mf6:
    rows.append({'source': 'cover/MF6/REPORT.md', 'item': title, 'country': '', 'classification': 'follow-up', 'owner': owner, 'disposition': detail})
for source, item, owner in [
    ('officialaudit/om1/MODEL_ERRORS.md', 'BR annual deduction constants', 'W3'),
    ('officialaudit/om1/MODEL_ERRORS.md', 'AT payroll cents and age-scope difference', 'W2'),
    ('officialaudit/om1/MODEL_ERRORS.md', 'UK alcohol strength precision', 'W2'),
    ('officialaudit/om2/MODEL_ERRORS.md', 'FR gift/inheritance rounding, CGI1724', 'W2'),
]:
    rows.append({'source': source, 'item': item, 'country': item[:2], 'classification': 'unconfirmed lead', 'owner': owner,
                 'disposition': 'Handed off for primary-law adjudication; not counted as a proven model error or installed fix'})
(W / 'work/dispositions.json').write_text(json.dumps(rows, indent=2))
lines = ['# MF8 source-indexed disposition inventory', '',
         'This inventory retains source entries, including overlapping reports. It is not a count of distinct legal defects. Installed work is limited to two native TR corrections; package-owned items are handed off, and unowned prerequisites remain open.', '',
         '| Source | Item | Owner | Disposition |', '|---|---|---|---|']
for r in rows:
    lines.append('| ' + ' | '.join(str(r[k]).replace('|', '/') for k in ['source', 'item', 'owner', 'disposition']) + ' |')
(W / 'ERRORS.md').write_text('\n'.join(lines) + '\n')
print(json.dumps({'source_entries': len(rows), 'by_source': {s: sum(x['source'] == s for x in rows) for s in sorted({x['source'] for x in rows})}}))
