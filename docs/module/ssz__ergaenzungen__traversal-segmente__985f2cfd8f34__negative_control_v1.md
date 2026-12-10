# negative_control_v1.lean

- Quelle: [eigen/ssz/ergaenzungen/traversal-segmente/985f2cfd8f34/negative_control_v1.lean](../../eigen/ssz/ergaenzungen/traversal-segmente/985f2cfd8f34/negative_control_v1.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_FULL_AUDIT_20261105/extensions/traversal_kernel_v1_20261106/bingsi_replication/lean/negative_control_v1.lean`; Zuordnung: SSZ-Ergänzung: traversal-segmente.
- SHA-256: `985f2cfd8f340cba0252b34ba2ee775a2659c6a88083442964b732541e09a565`; Arbeitsstand (mtime, UTC): `2026-11-06T22:18:33.938176+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: keine expliziten Treffer; Lean kann implizit `Init` laden.
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `OFFEN_ERWARTET_ROT` | [`negative_control_v1`](../../eigen/ssz/ergaenzungen/traversal-segmente/985f2cfd8f34/negative_control_v1.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-Traversalsegmente__negative_control_v1.compile.log) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `false_growth_closure` · theorem

[Original, Zeile 12](../../eigen/ssz/ergaenzungen/traversal-segmente/985f2cfd8f34/negative_control_v1.lean#L12). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem false_growth_closure
    {S : Type} (card : S → Nat)
    (step : S → S)
    (s0 : S)
    (h_grew : card (iterateStep step 2 s0) > card s0) :
    card (iterateStep step 2 s0) = card s0
```

Im Beweisskript sichtbar: `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
