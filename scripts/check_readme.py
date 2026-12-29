"""Check the README against the source files.

Every link of the form [name](file.lean#L10) must point to the line where `name` is declared,
other relative links must point to existing files, and the numbers of axiom checks and of
formal examples must be the ones in the test files.
"""

import re
import sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
readme = (root / "README.md").read_text(encoding="utf-8")
problems = []

theorem_links = re.findall(r"\[(\w+)\]\(([\w/.]+\.lean)#L(\d+)\)", readme)
if not theorem_links:
    problems.append("no theorem links found")
for name, file, line in theorem_links:
    path = root / file
    lines = path.read_text(encoding="utf-8").splitlines() if path.is_file() else []
    found = [i for i, s in enumerate(lines, 1) if re.match(rf"(theorem|def) {name}\b", s)]
    if found != [int(line)]:
        problems.append(f"{name}: README says {file} line {line}, declared at {found}")

for target in re.findall(r"\]\((?!https?:)([^)#]+)", readme):
    if not (root / target).exists():
        problems.append(f"missing file: {target}")

tests = sorted((root / "Tests").glob("*.lean")) + [root / "optimization/InexactGradientTests.lean"]
source = "\n".join(path.read_text(encoding="utf-8") for path in tests)
counts = {
    "axiom dependency checks": len(re.findall(r"^#guard_msgs in #print axioms", source, re.M)),
    "formal examples": len(re.findall(r"^example\b", source, re.M)),
}
for what, number in counts.items():
    if f"{number} {what}" not in readme:
        problems.append(f"the test files have {number} {what}, which is not what the README says")

for problem in problems:
    print(problem)
if problems:
    sys.exit(1)
print(f"README agrees with the source: {len(theorem_links)} theorem links,",
      ", ".join(f"{n} {what}" for what, n in counts.items()))
