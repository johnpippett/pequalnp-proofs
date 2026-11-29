import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74971

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [9, 0]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [5, 4]⟩], 13⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32539681 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74971

theorem PEqualNP.Outside.L_meta_74971 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 4 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32539681 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74971.witness, PEqualNP.Outside.L_meta_74971.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74971.witness_represents⟩
