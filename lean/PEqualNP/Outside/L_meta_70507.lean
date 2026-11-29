import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70507

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.or, [4, 1]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [12, 8]⟩, ⟨GateOp.or, [2, 14]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [0, 15]⟩, ⟨GateOp.or, [18, 13]⟩, ⟨GateOp.and, [18, 10]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.or, [1, 20]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.or, [21, 20]⟩, ⟨GateOp.and, [19, 24]⟩], 25⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133349 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70507

theorem PEqualNP.Outside.L_meta_70507 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133349 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70507.witness, PEqualNP.Outside.L_meta_70507.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70507.witness_represents⟩
