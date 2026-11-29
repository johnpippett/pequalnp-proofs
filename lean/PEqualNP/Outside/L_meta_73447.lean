import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73447

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [5, 1]⟩, ⟨GateOp.or, [11, 9]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [8, 13]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.and, [9, 10]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [17, 5]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.not, [18]⟩, ⟨GateOp.and, [19, 21]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.or, [16, 22]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690119 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73447

theorem PEqualNP.Outside.L_meta_73447 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690119 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73447.witness, PEqualNP.Outside.L_meta_73447.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73447.witness_represents⟩
