import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71692

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [6, 0]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.and, [9, 1]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.and, [14, 12]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.or, [20, 11]⟩, ⟨GateOp.and, [11, 20]⟩, ⟨GateOp.or, [13, 22]⟩, ⟨GateOp.not, [21]⟩, ⟨GateOp.or, [24, 23]⟩], 25⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20493703 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71692

theorem PEqualNP.Outside.L_meta_71692 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20493703 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71692.witness, PEqualNP.Outside.L_meta_71692.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71692.witness_represents⟩
