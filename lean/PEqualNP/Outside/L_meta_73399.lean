import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73399

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [3, 9]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.and, [11, 2]⟩, ⟨GateOp.or, [14, 13]⟩, ⟨GateOp.or, [12, 1]⟩, ⟨GateOp.and, [17, 16]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [15, 20]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24689955 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73399

theorem PEqualNP.Outside.L_meta_73399 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24689955 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73399.witness, PEqualNP.Outside.L_meta_73399.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73399.witness_represents⟩
