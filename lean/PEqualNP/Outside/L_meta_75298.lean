import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75298

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.and, [16, 14]⟩, ⟨GateOp.not, [17]⟩], 18⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33275375 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75298

theorem PEqualNP.Outside.L_meta_75298 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33275375 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75298.witness, PEqualNP.Outside.L_meta_75298.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75298.witness_represents⟩
