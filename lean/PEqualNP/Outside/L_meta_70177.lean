import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70177

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.and, [6, 13]⟩, ⟨GateOp.and, [11, 4]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.and, [10, 16]⟩, ⟨GateOp.or, [18, 15]⟩, ⟨GateOp.or, [14, 19]⟩, ⟨GateOp.or, [17, 20]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768962 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70177

theorem PEqualNP.Outside.L_meta_70177 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768962 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70177.witness, PEqualNP.Outside.L_meta_70177.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70177.witness_represents⟩
