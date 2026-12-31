"""Extract the pinned 2024 panel from an ECB eurofxref-hist.zip file.

Source © European Central Bank. USD and GBP per EUR, freely available at
https://www.ecb.europa.eu/stats/policy_and_exchange_rates/euro_reference_exchange_rates/html/index.en.html
The only changes here are row selection, ordering and column selection/renaming.
"""

import argparse
import csv
import hashlib
import re
import sys
from datetime import date
from decimal import Decimal
from io import StringIO, TextIOWrapper
from pathlib import Path
from zipfile import ZipFile

PANEL = Path(__file__).with_name("ecb-2024.csv")
DIGEST = "ff07778f07ad40f2dc791a784786da05a639189cb72baa0e4072293d588a74b1"


def extract(archive: Path) -> bytes:
    rates: dict[date, tuple[str, str]] = {}
    with ZipFile(archive) as raw, raw.open("eurofxref-hist.csv") as stream:
        reader = csv.DictReader(TextIOWrapper(stream, encoding="utf-8-sig"))
        headers = reader.fieldnames or []
        if any(headers.count(key) != 1 for key in ("Date", "USD", "GBP")):
            raise ValueError("expected unique Date, USD and GBP columns")
        for row in reader:
            day = date.fromisoformat(row["Date"])
            if day.year != 2024:
                continue
            pair = (row["USD"], row["GBP"])
            if day in rates or any(
                not v or not re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", v) or Decimal(v) <= 0
                for v in pair
            ):
                raise ValueError(f"invalid rates for {day}")
            rates[day] = pair
    out = StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(("date", "asset_a", "asset_b"))
    writer.writerows((d, *rates[d]) for d in sorted(rates))
    return out.getvalue().encode("ascii")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--check", action="store_true", help="verify the tracked panel")
    args = parser.parse_args()
    panel = extract(args.archive)
    if args.check:
        if hashlib.sha256(panel).hexdigest() != DIGEST or PANEL.read_bytes() != panel:
            raise SystemExit("ECB panel differs from the pinned projection")
        print(f"{PANEL.name} matches the archive and SHA-256 {DIGEST}")
    else:
        sys.stdout.buffer.write(panel)


if __name__ == "__main__":
    main()
