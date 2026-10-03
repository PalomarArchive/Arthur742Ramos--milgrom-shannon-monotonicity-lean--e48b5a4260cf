"""Write an exact-SHA, full-profile official reusable-workflow driver.

Use the generated file on a separate driver branch; it does not change the
immutable source commit. This tool prepares a file only and does not dispatch.
"""
import argparse
import re
import subprocess
from pathlib import Path

PIN = '65f0154ed776cd26c224254aa57b379137f28b0d'
REPOSITORY = 'Arthur742Ramos/milgrom-shannon-monotonicity-lean'
parser = argparse.ArgumentParser()
parser.add_argument('--commit', required=True)
parser.add_argument('--request-id', required=True)
parser.add_argument('--output', type=Path, required=True)
args = parser.parse_args()
assert re.fullmatch('[0-9a-f]{40}', args.commit), 'Commit must be an immutable full SHA'
assert re.fullmatch('[a-z0-9]{12}', args.request_id), 'Request ID must be twelve lowercase alphanumeric characters'
root = Path(__file__).resolve().parent.parent
assert subprocess.check_output(['git', 'cat-file', '-t', args.commit], cwd=root, text=True).strip() == 'commit', 'Source commit must exist locally'
assert not args.output.is_symlink()
content = f'''name: Palomar full mechanical preflight
run-name: Palomar full preflight for {args.commit[:7]}

on:
  push:
    branches: [palomar-full-preflight-{args.commit[:7]}]
  workflow_dispatch:

permissions:
  contents: read

concurrency:
  group: milgrom-full-preflight-{args.request_id}
  cancel-in-progress: false

jobs:
  # Driver branch and immutable submitted source are deliberately separate.
  # Workflow revision and pipeline_commit are the same full official SHA.
  palomar-preflight:
    uses: PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml@{PIN}
    with:
      repository: {REPOSITORY}
      commit: {args.commit}
      pipeline_commit: {PIN}
      request_id: {args.request_id}
      mode: full
      execution_profile: palomar-standard-v1
      options: '{{"comparator_config_path":"comparator.json","formalization_metadata_path":"formalization.yaml","authorization_relationship":"I am a responsible author or maintainer"}}'
'''
args.output.write_text(content)
print(f'Prepared exact source {args.commit}; workflow/pipeline {PIN}; request {args.request_id}')
