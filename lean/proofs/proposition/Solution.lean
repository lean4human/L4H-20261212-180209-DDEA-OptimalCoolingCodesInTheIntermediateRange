import Target

private theorem ddeaOneClass {n t w : ℕ} (hntw : t + w ≤ n) :
    ∃ classes : Fin 1 → Finset (Finset (Fin n)),
      CPECCIntermediateRange.IsCode t w classes := by
  classical
  let supports : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun support => support.card = w)
  refine ⟨fun _ => supports, ?_⟩
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro i support hmem
    exact (Finset.mem_filter.mp hmem).2
  · intro i hot hhot
    have hcompl : w ≤ (hotᶜ : Finset (Fin n)).card := by
      rw [Finset.card_compl]
      simp only [Fintype.card_fin, hhot]
      omega
    obtain ⟨support, hsubset, hcard⟩ :=
      Finset.exists_subset_card_eq hcompl
    refine ⟨support, ?_, ?_⟩
    · simp [supports, hcard]
    · exact Finset.subset_compl_iff_disjoint_right.mp hsubset
  · intro i j hij
    exact (hij (Subsingleton.elim i j)).elim

private theorem ddeaClassBound {n t w m : ℕ} (hw : 2 ≤ w) (ht : t ≤ n)
    (classes : Fin m → Finset (Finset (Fin n)))
    (hcode : CPECCIntermediateRange.IsCode t w classes) :
    m ≤ Fintype.card (Finset (Fin n)) := by
  classical
  obtain ⟨hot, _, hhot⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (n := t) (by simpa using ht)
  have hex (i : Fin m) : ∃ support ∈ classes i, Disjoint support hot :=
    hcode.2.2.1 i hot hhot
  let pick (i : Fin m) : Finset (Fin n) := Classical.choose (hex i)
  have hmem (i : Fin m) : pick i ∈ classes i := (Classical.choose_spec (hex i)).1
  have hinj : Function.Injective pick := by
    intro i j heq
    by_contra hij
    have hsmall := hcode.2.2.2 i j hij (pick i) (hmem i) (pick j) (hmem j)
    have hcard := hcode.2.1 i (pick i) (hmem i)
    simp only [← heq, Finset.inter_self] at hsmall
    omega
  simpa using Fintype.card_le_of_injective pick hinj

private theorem ddeaOptimal {n t w : ℕ} (hw : 8 ≤ w) (hntw : t + w ≤ n) :
    ∃ (m : ℕ) (classes : Fin m → Finset (Finset (Fin n))),
      CPECCIntermediateRange.IsCode t w classes ∧
        ∀ (k : ℕ) (other : Fin k → Finset (Finset (Fin n))),
          CPECCIntermediateRange.IsCode t w other → k ≤ m := by
  classical
  let bound := Fintype.card (Finset (Fin n))
  let candidates : Finset ℕ := (Finset.range (bound + 1)).filter
    (fun m => ∃ classes : Fin m → Finset (Finset (Fin n)),
      CPECCIntermediateRange.IsCode t w classes)
  obtain ⟨one, hone⟩ := ddeaOneClass hntw
  have hboundpos : 0 < bound := by
    letI : Nonempty (Finset (Fin n)) := ⟨∅⟩
    exact Fintype.card_pos
  have hone_mem : 1 ∈ candidates := by
    simp only [candidates, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, one, hone⟩
  have hnonempty : candidates.Nonempty := ⟨1, hone_mem⟩
  let best := candidates.max' hnonempty
  have hbest : best ∈ candidates := Finset.max'_mem _ _
  obtain ⟨_, classes, hcode⟩ := Finset.mem_filter.mp hbest
  refine ⟨best, classes, hcode, ?_⟩
  intro k other hother
  have ht : t ≤ n := by omega
  have hkbound : k ≤ bound := ddeaClassBound (by omega) ht other hother
  have hk : k ∈ candidates := by
    simp only [candidates, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, other, hother⟩
  exact candidates.le_max' k hk

private def ddeaValid (n t w : ℕ) : Prop :=
  8 ≤ w ∧ w - 3 ≤ t ∧ t < (w - 3) * ((w - 2) / 3) - 1 ∧ t + w ≤ n

private theorem ddeaPointwise (n t w : ℕ) :
    ∃ (m : ℕ) (classes : Fin m → Finset (Finset (Fin n))),
      ddeaValid n t w →
        CPECCIntermediateRange.IsCode t w classes ∧
          ∀ (k : ℕ) (other : Fin k → Finset (Finset (Fin n))),
            CPECCIntermediateRange.IsCode t w other → k ≤ m := by
  classical
  by_cases hvalid : ddeaValid n t w
  · obtain ⟨m, classes, hcode, hmax⟩ := ddeaOptimal hvalid.1 hvalid.2.2.2
    exact ⟨m, classes, fun _ => ⟨hcode, hmax⟩⟩
  · exact ⟨0, (fun _ => ∅), fun hv => (hvalid hv).elim⟩

private noncomputable def ddeaChoice (n t w : ℕ) :
    Σ m : ℕ, Fin m → Finset (Finset (Fin n)) :=
  ⟨Classical.choose (ddeaPointwise n t w),
    Classical.choose (Classical.choose_spec (ddeaPointwise n t w))⟩

private theorem ddeaChoice_spec (n t w : ℕ) (hvalid : ddeaValid n t w) :
    CPECCIntermediateRange.IsCode t w (ddeaChoice n t w).2 ∧
      ∀ (k : ℕ) (other : Fin k → Finset (Finset (Fin n))),
        CPECCIntermediateRange.IsCode t w other → k ≤ (ddeaChoice n t w).1 := by
  exact (Classical.choose_spec (Classical.choose_spec (ddeaPointwise n t w))) hvalid

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨(fun n t w => (ddeaChoice n t w).1),
    (fun n t w => (ddeaChoice n t w).2), ?_⟩
  intro n t w hw htw hupper hntw
  exact ddeaChoice_spec n t w ⟨hw, htw, hupper, hntw⟩
