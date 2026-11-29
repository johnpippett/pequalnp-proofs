import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73381

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [1]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.and, [7, 0]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.or, [9, 17]⟩, ⟨GateOp.and, [18, 12]⟩, ⟨GateOp.and, [16, 12]⟩, ⟨GateOp.not, [19]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.not, [22]⟩, ⟨GateOp.or, [22, 20]⟩], 25⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624555 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73381

theorem PEqualNP.Outside.L_meta_73381 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624555 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73381.witness, PEqualNP.Outside.L_meta_73381.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73381.witness_represents⟩
