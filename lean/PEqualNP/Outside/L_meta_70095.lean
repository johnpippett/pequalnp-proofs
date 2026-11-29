import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70095

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.or, [14, 9]⟩, ⟨GateOp.or, [12, 8]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.and, [16, 17]⟩], 18⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9740519 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70095

theorem PEqualNP.Outside.L_meta_70095 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9740519 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70095.witness, PEqualNP.Outside.L_meta_70095.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70095.witness_represents⟩
