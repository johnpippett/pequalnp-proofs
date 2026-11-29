import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73699

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 2]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.and, [11, 5]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [13, 10]⟩, ⟨GateOp.or, [12, 12]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [6, 19]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.and, [19, 18]⟩, ⟨GateOp.or, [10, 22]⟩, ⟨GateOp.not, [18]⟩, ⟨GateOp.and, [24, 18]⟩, ⟨GateOp.or, [19, 26]⟩], 27⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25935209 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73699

theorem PEqualNP.Outside.L_meta_73699 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25935209 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73699.witness, PEqualNP.Outside.L_meta_73699.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73699.witness_represents⟩
