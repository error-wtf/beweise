# TOOLCHAIN_LOCKS – Werkzeug- und Bibliotheksstand des strikten Replays

Erzeugt von `tools/build_toolchain_locks.py` aus der Quittung vom 2026-12-11T00:42:32Z. Maschinenlesbar: [TOOLCHAIN_LOCKS.json](TOOLCHAIN_LOCKS.json). Der Replay selbst prüft Version, Paketrevisionen und Hashes vor jedem Lauf; diese Datei hält den Stand fest, damit er außerhalb der Quittung lesbar ist.

## Werkzeuge

| Werkzeug | SHA-256 |
|---|---|
| `lean` | `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38` |
| `leanexport` | `c7c33370e238b31a7eb763c9c3f42f17677112d2c3e443a9155432480d791375` |
| `nanoda_bin` | `cbf13950fc4a48f635a0beceeb5ed32dd82568b870cfd081b6391c1f2cf02ba5` |

Lean: `Lean (version 4.35.0-rc4, x86_64-unknown-linux-gnu, commit c29b6dda4f7c20e3eeaa717c4e565663c5cfa364, Release)`. Toolchain: `/home/error/.elan/toolchains/leanprover--lean4---v4.35.0-rc4/bin`.

## Bibliothekspakete (Revisions-Pins)

| Paket | Revision |
|---|---|
| `Cli` | `82c11b9717083154aefc5fe8d4cba4bbf046298f` |
| `LeanSearchClient` | `234d9e074fbd6e911b920baf32db5291c3125be0` |
| `Qq` | `e7c4cdd2f1bf9df361ef7f621b4d6867012ab65e` |
| `aesop` | `04879b1e1de744d5c9777c8cf63fa55a8f652e5e` |
| `batteries` | `b71aaf60877e673fdb921f06f20987d12ee8a290` |
| `importGraph` | `579f558774c4ac6840e715ba60dabf3030619349` |
| `mathlib` | `2da3ab0a20dc0c66f56a557e37df39f7d36cb953` |
| `plausible` | `aef59637faa9e85fa2486acaaf906ce3f572af7c` |
| `proofwidgets` | `d5ad4a0b79fa7f9818fe1380d05a3f6143823c09` |

Mathlib.olean: `{"/home/error/math-verify/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean": "df3d148854c615417c004f53b2137f4ca0ebf3f9aa91645ddfb270d79ed6d94a"}`.

## Lake-Manifeste im Repo

„entspricht den Replay-Pins“ heißt: dasselbe Paketset und dieselbe Revisionen. Verbindlich ist nur `projekte/mathverify/lake-manifest.json` (der Paketsatz, den der Replay benutzt). Die anderen Manifeste gehören älteren Projektständen (Mason-Nachträge) oder fremden Beständen (Alpöge/Sernau mit Lean v4.35.0) und sind nicht Teil des Replays; Abweichungen dort sind festgehalten, aber kein Fehler.

| Manifest | SHA-256 | Toolchain | entspricht den Replay-Pins | Abweichungen |
|---|---|---|---|---|
| `eigen/riemann/math-verify/lake-manifest.json` | `6d7815e48a2ca3b4935f2300baa0c58fb32c539ac5247d04274bac7cb59b8a43` | leanprover/lean4:v4.35.0-rc4 | ja | – |
| `eigen/riemann/replay/lake-manifest.json` | `6d7815e48a2ca3b4935f2300baa0c58fb32c539ac5247d04274bac7cb59b8a43` | leanprover/lean4:v4.35.0-rc4 | ja | – |
| `eigen/ssz/lake-manifest.json` | `6d7815e48a2ca3b4935f2300baa0c58fb32c539ac5247d04274bac7cb59b8a43` | leanprover/lean4:v4.35.0-rc4 | ja | – |
| `eigen/ssz/nachtraege/NACHTRAG_MASON_E067_20261124/formal/lake-manifest.json` | `b8add8c8c843ed321ca516117e852903728d2bff3487d1409895fa08a34e2516` | leanprover/lean4:v4.35.0-rc4 | ja | – |
| `eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/lake-manifest.json` | `b8add8c8c843ed321ca516117e852903728d2bff3487d1409895fa08a34e2516` | leanprover/lean4:v4.35.0-rc4 | ja | – |
| `eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/lake-manifest.json` | `b8add8c8c843ed321ca516117e852903728d2bff3487d1409895fa08a34e2516` | leanprover/lean4:v4.35.0-rc4 | ja | – |
| `projekte/mathverify/lake-manifest.json` | `6d7815e48a2ca3b4935f2300baa0c58fb32c539ac5247d04274bac7cb59b8a43` | leanprover/lean4:v4.35.0-rc4 | ja | – |
| `third-party/alpoge-sernau-20261125/grh-compact/lake-manifest.json` | `1390a02c1729c30db51ee0b19ea7199a129ed899ac571a48956da719573590ae` | leanprover/lean4:v4.35.0 | nein | Cli, LeanSearchClient, Qq, aesop, batteries, importGraph, mathlib, plausible, proofwidgets |
| `third-party/alpoge-sernau-20261125/grh/lake-manifest.json` | `1390a02c1729c30db51ee0b19ea7199a129ed899ac571a48956da719573590ae` | leanprover/lean4:v4.35.0 | nein | Cli, LeanSearchClient, Qq, aesop, batteries, importGraph, mathlib, plausible, proofwidgets |

## Toolchain-Dateien im Repo

| Datei | Inhalt |
|---|---|
| `eigen/riemann/math-verify/lean-toolchain` | `leanprover/lean4:v4.35.0-rc4` |
| `eigen/riemann/replay/lean-toolchain` | `leanprover/lean4:v4.35.0-rc4` |
| `eigen/ssz/lean-toolchain` | `leanprover/lean4:v4.35.0-rc4` |
| `eigen/ssz/nachtraege/NACHTRAG_MASON_E067_20261124/formal/lean-toolchain` | `leanprover/lean4:v4.35.0-rc4` |
| `eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/lean-toolchain` | `leanprover/lean4:v4.35.0-rc4` |
| `eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/lean-toolchain` | `leanprover/lean4:v4.35.0-rc4` |
| `eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/lean-toolchain` | `leanprover/lean4:v4.35.0-rc4` |
| `projekte/mathverify/lean-toolchain` | `leanprover/lean4:v4.35.0-rc4` |
| `third-party/alpoge-sernau-20261125/grh-compact/lean-toolchain` | `leanprover/lean4:v4.35.0` |
| `third-party/alpoge-sernau-20261125/grh/lean-toolchain` | `leanprover/lean4:v4.35.0` |

## Nachprüfung auf dem Rechner

- lean --version und die drei Werkzeug-Hashes stimmen mit der Quittung überein.
- alle neun Pakete auf dem Rechner stehen auf den gepinnten Revisionen.

Quittung: `{"beendet_utc": "2026-12-11T00:42:32Z", "replay_sha256": "e2e0d7e9d334b71eb2007a010d7a84c1563d1e7ae991346652988a7259adabde", "modulliste_sha256": "17143bb8a79383ac82c77282f14f31c871ce8bd86c8c9099f1ef953273930abb"}`
