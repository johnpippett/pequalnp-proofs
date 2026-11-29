import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70264

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.and, [6, 3]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [0, 14]⟩, ⟨GateOp.or, [16, 8]⟩, ⟨GateOp.or, [17, 13]⟩, ⟨GateOp.or, [15, 3]⟩, ⟨GateOp.or, [6, 19]⟩, ⟨GateOp.and, [20, 18]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12920103 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70264

theorem PEqualNP.Outside.L_meta_70264 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12920103 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70264.witness, PEqualNP.Outside.L_meta_70264.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70264.witness_represents⟩
