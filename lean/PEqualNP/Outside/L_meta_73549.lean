import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73549

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [7, 4]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [12, 9]⟩, ⟨GateOp.and, [14, 6]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [17, 10]⟩, ⟨GateOp.or, [19, 13]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.or, [18, 21]⟩, ⟨GateOp.and, [20, 22]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755619 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73549

theorem PEqualNP.Outside.L_meta_73549 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755619 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73549.witness, PEqualNP.Outside.L_meta_73549.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73549.witness_represents⟩
