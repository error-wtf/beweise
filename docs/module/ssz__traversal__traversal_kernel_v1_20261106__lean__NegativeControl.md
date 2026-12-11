# NegativeControl.lean

- Quelle: [eigen/ssz/traversal/traversal_kernel_v1_20261106/lean/NegativeControl.lean](../../eigen/ssz/traversal/traversal_kernel_v1_20261106/lean/NegativeControl.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_FULL_AUDIT_20261105/extensions/traversal_kernel_v1_20261106/lean/NegativeControl.lean`; Zuordnung: SSZ: Traversal-Kernel und Kontrollen.
- SHA-256: `9fc9c4b1ecc28d469bb312dec4f07854441cb995ada12aaada6cc2276f9c0b70`; Arbeitsstand (mtime, UTC): `2026-11-06T20:33:52+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Std`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `OFFEN_ERWARTET_ROT` | [`lean.NegativeControl`](../../eigen/ssz/traversal/traversal_kernel_v1_20261106/lean/NegativeControl.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-TraversalKernelV1__lean_NegativeControl.compile.log) |

## Fachliche Einordnung

Bewusst für die Zurückweisung eingerichtete Kontrolle des Traversal-Checks. Ein Fehler oder offener Schritt im Test ist kein Forschungstheorem und darf im Zähler der Erfolge nicht auftauchen.

## Einzelaussagen

### `<anonym:3>` · example

[Original, Zeile 3](../../eigen/ssz/traversal/traversal_kernel_v1_20261106/lean/NegativeControl.lean#L3). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : (1 : Nat) + 1 = 1
```

Im Beweisskript sichtbar: `decide` (wertet eine entscheidbare Proposition aus).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
