import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73765

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 2]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [4, 2]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.and, [10, 15]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.and, [13, 18]⟩, ⟨GateOp.or, [14, 2]⟩, ⟨GateOp.and, [5, 15]⟩, ⟨GateOp.and, [11, 10]⟩, ⟨GateOp.and, [6, 7]⟩, ⟨GateOp.or, [19, 21]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25976297 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73765

theorem PEqualNP.Outside.L_meta_73765 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25976297 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73765.witness, PEqualNP.Outside.L_meta_73765.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73765.witness_represents⟩
