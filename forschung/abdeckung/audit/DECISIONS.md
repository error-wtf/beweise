# Entscheidungen und Weisungen (Arbeitsjournal)

Stand 2026-12-10T10:34:54Z. Reihenfolge: älteste zuerst. Nutzerangaben wörtlich, eigene Deutungen als solche gekennzeichnet.

| Datum | Wer | Entscheidung oder Weisung | Quelle |
|---|---|---|---|
| 10.12.2026 | Lino Casu (Chat) | „die ssz related lean sachen wurden alle von Lino Casu und Carmen Casu mit Hilfe von Hermes, Zcode und Codex gemacht - vermerke das im beweise repo“ | Chat; umgesetzt in `AUTHORS.md` und `docs/SSZ.md` |
| 10.12.2026 | Lino Casu (Chat) | „wie kommst du darauf ein python script zu schreiben wenn nen bash script reicht“ | Chat; Folgerung von ZCode: eine Funktion, ein Werkzeug. Das überflüssige Python-Werkzeug zur Vorprüfung ist entfernt; es gilt nur `tools/fix_research_permissions.sh` |
| 10.12.2026 | Lino Casu (Chat, über Bingsi) | Keine vorzeitigen Abschlussmeldungen; kein künstliches Grün; offene und widerlegte Aussagen bleiben als solche registriert; Carmens Original, Urheberschaft und Intuition bleiben gewahrt | mehrfach bekräftigt |
| 10.12.2026 | Lino Casu (Chat) | Masterprompt `SSZ_ZCODE_FULL_MASTERPROMPT_2026-12-10.txt` vollständig lesen und ausführen; `SSZ_PROOF.txt` berücksichtigen; Subagenten nutzen; persistentes Arbeitsjournal führen | Chat |
| 10.12.2026 | Lino Casu (Chat) | Reparaturskript als Bash unter `/home/error/Dokumente/fix_research_permissions.sh`; privilegierte Ausführung durch den Nutzer selbst | Chat |
| 10.12.2026 | Lino Casu (Chat) | Private medizinische, behördliche, finanzielle und persönliche Dateien in `Dokumente` sind nicht Teil des Auftrags: nicht öffnen, nicht hashen, nicht veröffentlichen | Chat |

Eigene Festlegungen von ZCode (änderbar, mit Begründung):

- Das neunte Ziel steht als eigenständiges Zusatztor `SSZPlateauGate.lean` neben Carmens unverändertem Tor `SSZExactClosureGate.lean`; der Replay verlangt das Scheitern beider Tore.
- Die Inventur erfasst Ordner mit mehr als 5000 Dateien und Archive mit mehr als 3000 Mitgliedern nur als Übersicht (Zählung, Hashes, Herkunftsnachweis aus dem Archivindex), mit vollständigem Einzelauszug auf Wunsch (`--voll`, außerhalb des Repos). Grund: die drei großen Lean-Archive haben allein 427 000 Mitglieder; ihre verschiedenen Inhalte und ihre Herkunft werden nach Herkunftspfad und Urhebervermerk getrennt ausgewiesen. Eine frühere, am 10.12.2026 10:34 getroffene Deutung, es handele sich um „Bau- und Fremdbestände von Lean-Arbeitsbäumen“, war unzutreffend und ist hiermit zurückgenommen (Beleg: Archivindex, siehe COMPLETE_SOURCE_INVENTORY.md).
- Von Bingsi genannte und aus früheren Sitzungen übernommene Zahlen werden erst nach eigener Messung verwendet.
