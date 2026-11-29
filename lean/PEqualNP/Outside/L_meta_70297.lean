import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70297

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [18, 17]⟩, ⟨GateOp.and, [16, 19]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12987623 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70297

theorem PEqualNP.Outside.L_meta_70297 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12987623 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70297.witness, PEqualNP.Outside.L_meta_70297.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70297.witness_represents⟩
