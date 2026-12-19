-- BlindTheory.Audit: Root integration module importing all 10 BlindTheory modules together.
-- Verifies zero namespace collisions and enables single-session `#print axioms` auditing.
import BlindTheory.Semantics
import BlindTheory.Invariants
import BlindTheory.Its
import BlindTheory.Theorems.OneOpBound
import BlindTheory.Theorems.L1H1D0Decidable
import BlindTheory.Theorems.TwoOpDecidable
import BlindTheory.Theorems.UniversalBct340
import BlindTheory.Theorems.UniversalCts785
import BlindTheory.Theorems.UniversalRc2cmCanon222
import BlindTheory.Theorems.UniversalRc2cmD0254

namespace BlindTheory

def blindTheoryVersion : String := "3.2.0-rc2"

end BlindTheory
