"""Check exact contract generation, complete proofs, all-constant audit, and hashes."""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path
from authored_declarations import ROOT, authored_names, declaration_inventory, lean_files, strip_comments

config = json.loads((ROOT / 'comparator.json').read_text())
assert set(config) == {'challenge_module', 'solution_module', 'theorem_names', 'definition_names', 'permitted_axioms'}
permitted = {'propext', 'Quot.sound', 'Classical.choice'}
assert set(config['permitted_axioms']) == permitted
assert config['challenge_module'] == 'Challenge' and config['solution_module'] == 'Solution'
assert config['theorem_names'] == ['MS1994.monotonicity_iff']
selected = config['theorem_names'] + config['definition_names']
assert len(selected) == len(set(selected)) and len(config['definition_names']) == 7
original = {file: (ROOT / file).read_bytes() for file in ['Challenge.lean', 'Solution.lean', 'comparator.json']}
subprocess.run([sys.executable, str(ROOT / 'scripts/make_challenge.py')], check=True, capture_output=True)
assert all((ROOT / file).read_bytes() == data for file, data in original.items()), 'Exact contract generation drift'
for file in lean_files() + sorted(ROOT.glob('scripts/*.lean')):
    source = strip_comments(file.read_text())
    assert source.startswith('module\n'), file
    assert not re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|ofReduceBool|implemented_by)\b', source), file
    assert len(file.read_text().splitlines()) <= 10000, file
challenge = ROOT / 'Challenge.lean'
assert len(challenge.read_bytes()) < 32 * 1024 and len(challenge.read_text().splitlines()) <= 300
inventory = json.loads((ROOT / 'evidence/authored-declarations.json').read_text())
names = authored_names()
assert names == [row['name'] for row in inventory['declarations']]
for file, expected in inventory['sources_sha256'].items():
    assert hashlib.sha256((ROOT / file).read_bytes()).hexdigest() == expected, file
log = (ROOT / 'evidence/final-axioms.log').read_text()
rows = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log))
rows.update({name: '' for name in re.findall(r"'([^']+)' does not depend on any axioms", log)})
assert set(rows) == set(names), ('Explicit axiom coverage mismatch', set(names) - set(rows))
for name, used in rows.items():
    assert set(re.findall(r'[A-Za-z][A-Za-z0-9_.]*', used)) <= permitted, (name, used)
def check_environment(file, explicit_names):
    text = (ROOT / 'evidence' / file).read_text()
    entries = re.findall(r'ENV-AUDIT ([\w.]+) ([^:]+):', text)
    count = re.search(r'ENV-AUDIT PASS: (\d+) authored constants', text)
    assert count and int(count[1]) == len(entries), file
    assert set(explicit_names) <= {name for _, name in entries}, file
    return int(count[1])
solution_count = check_environment('environment-axioms.log', names)
reference_names = [row['name'] for row in declaration_inventory([challenge])]
reference_count = check_environment('challenge-environment-axioms.log', reference_names)
files = lean_files() + [ROOT / name for name in
    ['lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'comparator.json',
     'formalization.yaml', 'README.md', 'CITATION.cff', 'LICENSE']]
files += sorted(ROOT.glob('scripts/*.py')) + sorted(ROOT.glob('scripts/*.sh')) + sorted(ROOT.glob('scripts/*.lean'))
files += sorted(ROOT.glob('.github/workflows/*.yml'))
record = {'source_files_sha256': {str(file.relative_to(ROOT)): hashlib.sha256(file.read_bytes()).hexdigest() for file in sorted(files)},
          'authored_declaration_count': len(names), 'solution_environment_constants': solution_count,
          'challenge_environment_constants': reference_count, 'selected_theorems': config['theorem_names'],
          'selected_definitions': config['definition_names'], 'lean': (ROOT / 'lean-toolchain').read_text().strip(),
          'mathlib': '065356127b1dc0016f66b7283ce0ce2c4055aa55'}
manifest = ROOT / 'evidence/verification-manifest.json'
if '--record' in sys.argv:
    manifest.write_text(json.dumps(record, indent=2) + '\n')
else:
    assert json.loads(manifest.read_text()) == record, 'Verification source hash drift'
print(f'Package passes: {len(names)} explicit declarations; {solution_count} Solution/library and {reference_count} Challenge constants audited')
