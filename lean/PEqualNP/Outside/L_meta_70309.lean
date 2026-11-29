import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70309

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 2]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.and, [17, 12]⟩, ⟨GateOp.or, [16, 18]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999267 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70309

theorem PEqualNP.Outside.L_meta_70309 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999267 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70309.witness, PEqualNP.Outside.L_meta_70309.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70309.witness_represents⟩
