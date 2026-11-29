import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70402

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [0, 14]⟩, ⟨GateOp.or, [2, 14]⟩, ⟨GateOp.and, [7, 16]⟩, ⟨GateOp.and, [13, 6]⟩, ⟨GateOp.or, [17, 12]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.and, [5, 15]⟩, ⟨GateOp.or, [20, 21]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15997091 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70402

theorem PEqualNP.Outside.L_meta_70402 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15997091 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70402.witness, PEqualNP.Outside.L_meta_70402.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70402.witness_represents⟩
