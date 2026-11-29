import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70504

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [13, 6]⟩, ⟨GateOp.or, [5, 16]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.and, [12, 15]⟩, ⟨GateOp.or, [19, 14]⟩, ⟨GateOp.or, [12, 18]⟩, ⟨GateOp.or, [17, 20]⟩, ⟨GateOp.and, [19, 12]⟩, ⟨GateOp.and, [22, 18]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133345 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70504

theorem PEqualNP.Outside.L_meta_70504 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133345 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70504.witness, PEqualNP.Outside.L_meta_70504.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70504.witness_represents⟩
