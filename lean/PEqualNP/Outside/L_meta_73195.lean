import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73195

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 4]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.or, [8, 15]⟩, ⟨GateOp.and, [8, 16]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.and, [12, 19]⟩, ⟨GateOp.or, [20, 13]⟩, ⟨GateOp.or, [21, 18]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620323 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73195

theorem PEqualNP.Outside.L_meta_73195 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620323 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73195.witness, PEqualNP.Outside.L_meta_73195.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73195.witness_represents⟩
