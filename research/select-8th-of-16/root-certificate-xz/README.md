# Conditional root certificate archive

This is the exact independently replayed ordinary computational certificate for ruling out depth 28, not a Lean proof, and still conditional on published numerical lower contracts. The replay checked 583,440 nodes and 143,755 base contracts; the complete checker log is in the parent directory. Do not treat numerical inputs as axioms in a final Lean submission.

Reconstruct from this folder with `cat part[0-9][0-9][0-9] > root-condensed-with-median.json.xz` then `xz -t root-condensed-with-median.json.xz` and `xz -dc root-condensed-with-median.json.xz | gzip -n > ../root-condensed-with-median.json.gz`. The gzip container hash may differ, but JSON bytes must match the SHA below. Replay from the parent directory with `python verify_root_stream_fast.py root-condensed-with-median.json.gz` (see script arguments and prerequisites).

- 56 ordered chunks; concatenated xz size 33,266,420 bytes.
- XZ SHA-256: e37558476d3d7be5152b2a74be189f3830f708d650dafd8cae8d1cb7feefd626
- Raw JSON SHA-256: 99e59ff700311f70b011e05a15c1627f951aa04a6ceb02e0f446995100cf84ee
