import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70536

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.or, [15, 10]⟩], 16⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16227427 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70536

theorem PEqualNP.Outside.L_meta_70536 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16227427 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70536.witness, PEqualNP.Outside.L_meta_70536.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70536.witness_represents⟩
