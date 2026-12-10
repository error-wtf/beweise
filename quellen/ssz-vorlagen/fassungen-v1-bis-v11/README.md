# Sammeldateien der älteren Fassungen

Zehn unveränderte `SSZPaperAll.lean`-Dateien aus den Fassungen v1 bis v11 der Lean-Formalisierung. Sie enthalten
keine Sätze, nur Importlisten über Modulen, die alle im Gesamtmanuskript V1–V12 liegen. Bis zum 10. Dezember 2026
waren sie die einzigen Lean-Dateien dieser Ordner, die nicht im Repo standen; alle anderen sind bytegleich mit den
Vorlagen unter [SSZ_Lean_Formalisierung_v12/](../SSZ_Lean_Formalisierung_v12/), [SSZ_V15_Back_to_the_Core/](../SSZ_V15_Back_to_the_Core/)
und den Phasenmodellen.

| Ablage hier | Herkunft (unter `/home/error/Dokumente/`) | Importe |
|---|---|---:|
| `SSZ_Lean_Formalisierung/` | `V13/originalarchive/SSZ_Lean_Formalisierung/lean/` | 11 |
| `lean/` | `V13/originalarchive/lean/`, bytegleich in `lean/` | 13 |
| `SSZ_Lean_Formalisierung_v4/` bis `_v10/` | `V13/originalarchive/SSZ_Lean_Formalisierung_v4/lean/` bis `_v10/lean/` | 14 bis 21 |
| `SSZ_Lean_Formalisierung_v11/` | `V13/originalarchive/SSZ_Lean_Formalisierung_v11/lean/`, bytegleich in `V11-Fortsetzung/SSZ_Lean_Formalisierung_v11/lean/` | 22 |

Prüfung: Gruppe `SSZ-Fassungen` im strikten Replay, jede Datei mit `-DwarningAsError=true` gegen die korrigierten
Module des Gesamtmanuskripts kompiliert, ohne eigene Theoreme ([Register](../../../forschung/REGISTER.md)).

[ABGLEICH.json](ABGLEICH.json) ordnet jede Lean-Datei der 24 verglichenen Ortsordner (285 Vorkommen, 57 verschiedene
Dateien) ihrer bytegleichen Datei im Repo zu; `tools/verify_versions.py` erzeugt und prüft den Abgleich. Die
Hashes stehen dort, nicht hier.
