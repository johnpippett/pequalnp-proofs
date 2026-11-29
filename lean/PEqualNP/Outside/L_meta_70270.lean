import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70270

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.or, [0, 15]⟩, ⟨GateOp.or, [5, 16]⟩, ⟨GateOp.and, [17, 18]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950659 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70270

theorem PEqualNP.Outside.L_meta_70270 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950659 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70270.witness, PEqualNP.Outside.L_meta_70270.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70270.witness_represents⟩
