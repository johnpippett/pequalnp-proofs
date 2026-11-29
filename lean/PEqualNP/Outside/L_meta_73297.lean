import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73297

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [6, 0]⟩, ⟨GateOp.and, [7, 8]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [12, 16]⟩, ⟨GateOp.or, [3, 15]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.and, [19, 12]⟩, ⟨GateOp.and, [19, 18]⟩, ⟨GateOp.or, [21, 17]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624225 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73297

theorem PEqualNP.Outside.L_meta_73297 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624225 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73297.witness, PEqualNP.Outside.L_meta_73297.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73297.witness_represents⟩
