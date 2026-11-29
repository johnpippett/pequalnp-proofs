import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72174

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 9]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [13, 7]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.and, [8, 8]⟩, ⟨GateOp.or, [0, 14]⟩, ⟨GateOp.and, [15, 11]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.and, [18, 20]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21646959 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_72174

theorem PEqualNP.Outside.L_meta_72174 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21646959 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72174.witness, PEqualNP.Outside.L_meta_72174.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_72174.witness_represents⟩
