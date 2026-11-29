import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73501

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 7]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [4, 3]⟩, ⟨GateOp.and, [9, 3]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [9, 14]⟩, ⟨GateOp.and, [15, 10]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.or, [20, 13]⟩, ⟨GateOp.or, [21, 11]⟩, ⟨GateOp.not, [19]⟩, ⟨GateOp.and, [23, 22]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690155 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73501

theorem PEqualNP.Outside.L_meta_73501 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690155 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73501.witness, PEqualNP.Outside.L_meta_73501.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73501.witness_represents⟩
