import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73609

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [9]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.and, [2, 11]⟩, ⟨GateOp.or, [1, 14]⟩, ⟨GateOp.and, [13, 10]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [18, 9]⟩, ⟨GateOp.and, [20, 19]⟩, ⟨GateOp.not, [20]⟩, ⟨GateOp.or, [15, 21]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.not, [23]⟩], 25⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24792559 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73609

theorem PEqualNP.Outside.L_meta_73609 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24792559 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73609.witness, PEqualNP.Outside.L_meta_73609.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73609.witness_represents⟩
