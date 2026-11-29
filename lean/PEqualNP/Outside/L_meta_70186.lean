import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70186

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 5]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [7, 7]⟩, ⟨GateOp.and, [4, 13]⟩, ⟨GateOp.or, [3, 1]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11770016 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70186

theorem PEqualNP.Outside.L_meta_70186 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11770016 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70186.witness, PEqualNP.Outside.L_meta_70186.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70186.witness_represents⟩
