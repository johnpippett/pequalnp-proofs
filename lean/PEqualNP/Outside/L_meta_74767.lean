import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74767

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 8]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.and, [5, 10]⟩, ⟨GateOp.or, [12, 6]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [7, 0]⟩, ⟨GateOp.or, [14, 7]⟩, ⟨GateOp.and, [17, 15]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.not, [19]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.or, [5, 19]⟩, ⟨GateOp.not, [18]⟩, ⟨GateOp.and, [23, 22]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983787 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74767

theorem PEqualNP.Outside.L_meta_74767 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983787 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74767.witness, PEqualNP.Outside.L_meta_74767.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74767.witness_represents⟩
