import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70537

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [4, 3]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [7, 12]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.or, [16, 2]⟩, ⟨GateOp.or, [17, 0]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.and, [14, 18]⟩, ⟨GateOp.or, [20, 19]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16227459 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70537

theorem PEqualNP.Outside.L_meta_70537 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16227459 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70537.witness, PEqualNP.Outside.L_meta_70537.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70537.witness_represents⟩
