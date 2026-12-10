# ppn_beta_extraction.lean

- Quelle: [eigen/ssz/ergaenzungen/transport/0a0572adce7c/ppn_beta_extraction.lean](../../eigen/ssz/ergaenzungen/transport/0a0572adce7c/ppn_beta_extraction.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_TRANSPORTKETTE_20261024/lean/ppn_beta_extraction.lean`; Zuordnung: SSZ-Ergänzung: transport.
- SHA-256: `0a0572adce7cf1c376ad0a009d63a7d6aa17c5af1a8782966fe51ba5d72e3989`; Arbeitsstand (mtime, UTC): `2026-10-25T00:43:04.291548+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.Data.Real.Basic`, `Mathlib.Tactic`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 7 Theorem-Einträge | [`ppn_beta_extraction`](../../eigen/ssz/ergaenzungen/transport/0a0572adce7c/ppn_beta_extraction.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-TransportErg__ppn_beta_extraction.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-TransportErg__ppn_beta_extraction.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `ppn_beta_extraction` · theorem

[Original, Zeile 39](../../eigen/ssz/ergaenzungen/transport/0a0572adce7c/ppn_beta_extraction.lean#L39). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem ppn_beta_extraction (q β : ℝ) :
    (q = 2 * β) ↔ (β = ppnBeta q)
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `ppn_beta_unique` · theorem

[Original, Zeile 51](../../eigen/ssz/ergaenzungen/transport/0a0572adce7c/ppn_beta_extraction.lean#L51). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem ppn_beta_unique (q β₁ β₂ : ℝ) (h₁ : q = 2 * β₁) (h₂ : q = 2 * β₂) :
    β₁ = β₂
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `m3_beta` · theorem

[Original, Zeile 59](../../eigen/ssz/ergaenzungen/transport/0a0572adce7c/ppn_beta_extraction.lean#L59). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem m3_beta : ppnBeta 5 = 5 / 2
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `b5_series_from_beta` · theorem

[Original, Zeile 63](../../eigen/ssz/ergaenzungen/transport/0a0572adce7c/ppn_beta_extraction.lean#L63). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem b5_series_from_beta : ppnBeta 6 = 3
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `solar_beta` · theorem

[Original, Zeile 67](../../eigen/ssz/ergaenzungen/transport/0a0572adce7c/ppn_beta_extraction.lean#L67). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem solar_beta : ppnBeta 2 = 1
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
