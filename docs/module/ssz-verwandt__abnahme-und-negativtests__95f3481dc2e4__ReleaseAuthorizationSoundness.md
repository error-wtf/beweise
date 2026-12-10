# ReleaseAuthorizationSoundness.lean

- Quelle: [eigen/ssz-verwandt/abnahme-und-negativtests/95f3481dc2e4/ReleaseAuthorizationSoundness.lean](../../eigen/ssz-verwandt/abnahme-und-negativtests/95f3481dc2e4/ReleaseAuthorizationSoundness.lean)
- Herkunft im Arbeitsbestand: `beweise/adjudikation-v4/abnahme/ReleaseAuthorizationSoundness.lean`; Zuordnung: SSZ-Bezug: abnahme-und-negativtests.
- SHA-256: `95f3481dc2e4e37f323d8d4680039cf2903da3d356969828115b2f1d3c015f6d`; Arbeitsstand (mtime, UTC): `2026-11-25T03:35:27.246561+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `AxiomPolicySoundness`, `SourceArtifactBinding`, `ScientificVerdictSeparation`
- Namespace-Zeilen: `Audit`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 8 Theorem-Einträge | [`ReleaseAuthorizationSoundness`](../../eigen/ssz-verwandt/abnahme-und-negativtests/95f3481dc2e4/ReleaseAuthorizationSoundness.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-AbnahmeNegativ__ReleaseAuthorizationSoundness.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-AbnahmeNegativ__ReleaseAuthorizationSoundness.json) |

## Fachliche Einordnung

Funktion im Archiv: [Bezug und Aussagegrenzen](../SSZ-VERWANDT.md). Byteverschiedene Arbeitsstände bleiben getrennt. Nur die Quellen mit ausgewiesenem Replay wurden hier neu geprüft.

## Einzelaussagen

### `release_implies_binding` · theorem

[Original, Zeile 17](../../eigen/ssz-verwandt/abnahme-und-negativtests/95f3481dc2e4/ReleaseAuthorizationSoundness.lean#L17). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem release_implies_binding {i : Inputs} (h : authorize i = true) : i.refLock = i.actualLock
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `empty_never_passes` · theorem

[Original, Zeile 18](../../eigen/ssz-verwandt/abnahme-und-negativtests/95f3481dc2e4/ReleaseAuthorizationSoundness.lean#L18). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem empty_never_passes (i : Inputs) (h : i.required = []) : authorize i = false
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `missing_blocks` · theorem

[Original, Zeile 19](../../eigen/ssz-verwandt/abnahme-und-negativtests/95f3481dc2e4/ReleaseAuthorizationSoundness.lean#L19). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem missing_blocks (i : Inputs) {n : Nat} (hn : n ∈ i.required) (hm : i.received n = none) : authorize i = false
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
