import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75025

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 0]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [6, 10]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.and, [11, 7]⟩, ⟨GateOp.or, [13, 4]⟩, ⟨GateOp.or, [15, 5]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.or, [16, 12]⟩, ⟨GateOp.and, [17, 9]⟩, ⟨GateOp.and, [17, 8]⟩, ⟨GateOp.or, [18, 14]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32808099 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75025

theorem PEqualNP.Outside.L_meta_75025 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32808099 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75025.witness, PEqualNP.Outside.L_meta_75025.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75025.witness_represents⟩
