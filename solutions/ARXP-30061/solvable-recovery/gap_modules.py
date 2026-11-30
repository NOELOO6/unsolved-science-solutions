"""Obtain the simple prime-field modules of bounded order from GAP's regular module."""
from pathlib import Path
import shutil
import subprocess


def gap_modules(n,table):
    gap = shutil.which("gap")
    if gap is None:
        raise RuntimeError("The general module provider requires GAP (the gap-core and gap-libs packages).")
    # GAP's right regular permutation matrices multiply in the table order.
    # The returned matrix homomorphisms act on column vectors in our decoder.
    cayley = [[int(v)+1 for v in row] for row in table]
    program = Path(__file__).with_name("modules.g").read_text()
    script = f"ReadModules({int(n)}, {cayley});\nQUIT;\n"
    process = subprocess.run([gap,"-q","-b","-T"],input=program+"\n"+script,text=True,
                             capture_output=True,check=True)
    records = process.stdout.splitlines()
    if "FINISHED" not in records:
        raise ValueError(f"GAP could not finish the module computation: {process.stderr}")
    records = iter(records)
    for record in records:
        if not record.startswith("MODULE "):
            continue
        p,d = map(int,record.split()[1:])
        entries = []
        for line in records:
            if line == "ENDMODULE":
                break
            entries.append(int(line))
        if len(entries)!=len(table)*d*d:
            raise ValueError("Unexpected action-matrix dimensions")
        matrices = [[entries[(q*d+i)*d:(q*d+i+1)*d] for i in range(d)] for q in range(len(table))]
        yield p,matrices
