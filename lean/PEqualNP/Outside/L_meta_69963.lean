import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69963

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.and, [10, 15]⟩, ⟨GateOp.or, [16, 13]⟩], 17⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9640129 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_69963

theorem PEqualNP.Outside.L_meta_69963 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9640129 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69963.witness, PEqualNP.Outside.L_meta_69963.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_69963.witness_represents⟩
