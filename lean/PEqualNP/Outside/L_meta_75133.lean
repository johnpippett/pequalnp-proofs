import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75133

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [9]⟩, ⟨GateOp.and, [4, 4]⟩, ⟨GateOp.and, [1, 1]⟩, ⟨GateOp.or, [10, 11]⟩], 13⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33013231 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75133

theorem PEqualNP.Outside.L_meta_75133 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 4 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33013231 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75133.witness, PEqualNP.Outside.L_meta_75133.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75133.witness_represents⟩
