# Probe.lean

- Quelle: [eigen/methodik/math-verify/Mathverify/Probe.lean](../../eigen/methodik/math-verify/Mathverify/Probe.lean)
- Herkunft im Arbeitsbestand: `math-verify/Mathverify/Probe.lean`; Zuordnung: math-verify: Arbeitsbestand.
- SHA-256: `750e9bd70530268f6b4b0aef1a7839d83d0c7372d0edded2262773df27417463`; Arbeitsstand (mtime, UTC): `2026-11-08T13:16:44+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`Probe`](../../eigen/methodik/math-verify/Mathverify/Probe.lean) | [Quittung](../../forschung/belege/quittung.json) |
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`Mathverify.Probe`](../../projekte/mathverify/Mathverify/Probe.lean) | [Quittung](../../forschung/belege/quittung.json) |
| Mathverify-Replay 03.12. | `ELABORATION_FAILED` | [`Mathverify.Probe`](../../projekte/mathverify/Mathverify/Probe.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.Probe.build.log) |

## Fachliche Einordnung

Hilfsdatei zum Erproben verfügbarer Lean-API, keine selbständige Beweisbehauptung.

## Einzelaussagen

### `<anonym:5>` · example

[Original, Zeile 5](../../eigen/methodik/math-verify/Mathverify/Probe.lean#L5). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : (0:ℂ) = conj (0:ℂ)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
