import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75121

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [1, 9]⟩, ⟨GateOp.and, [8, 10]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.or, [4, 15]⟩], 16⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33012967 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75121

theorem PEqualNP.Outside.L_meta_75121 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33012967 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75121.witness, PEqualNP.Outside.L_meta_75121.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75121.witness_represents⟩
