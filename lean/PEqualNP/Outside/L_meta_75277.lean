import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75277

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.and, [8, 0]⟩, ⟨GateOp.or, [10, 15]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [16, 7]⟩, ⟨GateOp.and, [14, 18]⟩, ⟨GateOp.not, [19]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33275235 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75277

theorem PEqualNP.Outside.L_meta_75277 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33275235 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75277.witness, PEqualNP.Outside.L_meta_75277.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75277.witness_represents⟩
