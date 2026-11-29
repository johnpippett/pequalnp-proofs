import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74755

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [5]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.and, [6, 4]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [4, 1]⟩, ⟨GateOp.and, [7, 14]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [11, 15]⟩, ⟨GateOp.or, [12, 17]⟩, ⟨GateOp.and, [9, 13]⟩, ⟨GateOp.or, [19, 16]⟩, ⟨GateOp.or, [18, 20]⟩, ⟨GateOp.not, [21]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983777 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74755

theorem PEqualNP.Outside.L_meta_74755 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983777 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74755.witness, PEqualNP.Outside.L_meta_74755.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74755.witness_represents⟩
