import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70011

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 3]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.and, [5, 13]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.or, [14, 16]⟩], 17⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673760 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70011

theorem PEqualNP.Outside.L_meta_70011 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673760 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70011.witness, PEqualNP.Outside.L_meta_70011.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70011.witness_represents⟩
