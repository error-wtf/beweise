# CheckConditioning.lean

- Quelle: [eigen/ssz-verwandt/abschluss-und-kondition/601119ceaf10/CheckConditioning.lean](../../eigen/ssz-verwandt/abschluss-und-kondition/601119ceaf10/CheckConditioning.lean)
- Herkunft im Arbeitsbestand: `beweise/belegbindung-v2/closure/formal/CheckConditioning.lean`; Zuordnung: SSZ-Bezug: abschluss-und-kondition.
- SHA-256: `601119ceaf1020a23c2eb12150d9806a2a46dfa0205fbd7583b3f77cd1d4571b`; Arbeitsstand (mtime, UTC): `2026-11-25T02:32:59.018707+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `ConstraintConditioning`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 0 Theorem-Einträge | [`CheckConditioning`](../../eigen/ssz-verwandt/abschluss-und-kondition/601119ceaf10/CheckConditioning.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Einzelbezug__CheckConditioning.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-Einzelbezug__CheckConditioning.json) |

## Fachliche Einordnung

Funktion im Archiv: [Bezug und Aussagegrenzen](../SSZ-VERWANDT.md). Byteverschiedene Arbeitsstände bleiben getrennt. Nur die Quellen mit ausgewiesenem Replay wurden hier neu geprüft.

## Einzelaussagen

### `<anonym:5>` · example

[Original, Zeile 5](../../eigen/ssz-verwandt/abschluss-und-kondition/601119ceaf10/CheckConditioning.lean#L5). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example {R : Type*} [NormedRing R] [CompleteSpace R] (u : Rˣ) (e : R)
    (h : ‖(↑u⁻¹ : R) * e‖ < 1) :
    ∃ v : Rˣ, (↑v : R) = ↑u + e ∧
      ‖(↑v⁻¹ : R) - (↑u⁻¹ : R)‖ ≤ ‖(↑u⁻¹ : R) * e‖ * ‖(↑u⁻¹ : R)‖ / (1 - ‖(↑u⁻¹ : R) * e‖)
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
