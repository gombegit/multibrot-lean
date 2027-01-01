/-
Private general-degree Multibrot. True closure and connectedness of
standard radial annular crosscuts and exact upper boundary traces of
the intervening sectors; no lower-end local connectivity is assumed.
-/
module
public import GeneralMultibrot.ActualAnnularOrderedGateCuts
public import GeneralMultibrot.FilledCoverWidth

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.AnnularTurnLift GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.BoundedUniversalCoverCore GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.BoundedCoverWidth
noncomputable section
namespace GeneralMultibrot.ActualAnnularCutClosures
set_option maxHeartbeats 1800000

/-- A standard radial cut with genuine physical limits at both ends
has compact connected closure equal precisely to the open cut and
its two landing points. -/
theorem actual_radial_cut_closure {Ω K:Set ℂ} {R:ℂ→ℂ} {h s:ℝ}
    (A:AnnularStripCover h (Ω\K) R) (hΩb:IsBounded Ω)
    {l u:ℂ} (hl:Tendsto (fun t:ℝ=>R ((t:ℂ)+(s:ℂ)*I)) (𝓝[>] 0) (𝓝 l))
    (hu:Tendsto R (𝓝[verticalStrip h] ((h:ℂ)+(s:ℂ)*I)) (𝓝 u)) :
    let C:=R '' cutStrip h s
    IsCompact (closure C)∧IsPreconnected (closure C)∧
      closure C=C∪{l,u} := by
  dsimp only
  let C:=R '' cutStrip h s
  let P:=fun t:ℝ=>(t:ℂ)+(s:ℂ)*I
  have hP:Continuous P:=by fun_prop
  have hEq:cutStrip h s=P '' Ioo 0 h:=by
    ext z
    constructor
    · intro hz
      refine ⟨z.re,hz.1,?_⟩
      apply Complex.ext <;> simp [P,hz.2]
    · rintro ⟨t,ht,rfl⟩
      exact ⟨by simpa [P,verticalStrip] using ht,by simp [P]⟩
  have hCsub:C⊆Ω:=by
    intro z hz
    obtain ⟨w,hw,he⟩:=hz
    exact he ▸ (A.maps hw.1).1
  have hCc:IsCompact (closure C):=Metric.isCompact_of_isClosed_isBounded isClosed_closure (hΩb.subset hCsub).closure
  have hCp:IsPreconnected C:=by
    rw [show C=R '' cutStrip h s from rfl,hEq,image_image]
    refine isPreconnected_Ioo.image _ (A.holo.continuousOn.comp hP.continuousOn ?_)
    intro t ht
    exact (show P t∈cutStrip h s from hEq.symm ▸ ⟨t,ht,rfl⟩).1
  have hUpper:Tendsto (R∘P) (𝓝[<] h) (𝓝 u):=by
    apply hu.comp
    refine tendsto_nhdsWithin_iff.2 ⟨hP.continuousAt.tendsto.comp nhdsWithin_le_nhds,?_⟩
    filter_upwards [Ioo_mem_nhdsLT A.pos] with t ht
    simpa [P,verticalStrip] using ht
  have hlCl:l∈closure C:=mem_closure_of_tendsto hl (by
    filter_upwards [Ioo_mem_nhdsGT A.pos] with t ht
    exact ⟨P t,hEq.symm ▸ ⟨t,ht,rfl⟩,rfl⟩)
  have huCl:u∈closure C:=mem_closure_of_tendsto hUpper (by
    filter_upwards [Ioo_mem_nhdsLT A.pos] with t ht
    exact ⟨P t,hEq.symm ▸ ⟨t,ht,rfl⟩,rfl⟩)
  refine ⟨hCc,hCp.closure,subset_antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨y,hy,hY⟩:=mem_closure_iff_seq_limit.1 hz
    have hEach(n:ℕ):∃t∈Ioo 0 h,R (P t)=y n:=by
      obtain ⟨w,hw,he⟩:=hy n
      obtain ⟨t,ht,htw⟩:=hEq ▸ hw
      exact ⟨t,ht,(congrArg R htw).trans he⟩
    choose t ht htEq using hEach
    obtain ⟨T,hT,ψ,hψ,hTL⟩:=isCompact_Icc.tendsto_subseq (x:=t) (fun n=>Ioo_subset_Icc_self (ht n))
    have hZ:Tendsto (fun n=>R (P (t (ψ n)))) atTop (𝓝 z):=by
      simp only [htEq]
      exact hY.comp hψ.tendsto_atTop
    rcases hT.1.eq_or_lt with he|hT0
    · have hL: Tendsto (t∘ψ) atTop (𝓝[>] 0):=tendsto_nhdsWithin_iff.2
        ⟨by rw [he];exact hTL,Eventually.of_forall fun n=>(ht (ψ n)).1⟩
      exact Or.inr (Or.inl (tendsto_nhds_unique hZ (hl.comp hL)))
    rcases hT.2.eq_or_lt with he|hTh
    · have hL:Tendsto (t∘ψ) atTop (𝓝[<] h):=tendsto_nhdsWithin_iff.2
        ⟨he ▸ hTL,Eventually.of_forall fun n=>(ht (ψ n)).2⟩
      exact Or.inr (Or.inr (tendsto_nhds_unique hZ (hUpper.comp hL)))
    · have hPT:P T∈verticalStrip h:=by simpa [P,verticalStrip] using And.intro hT0 hTh
      have hPL:Tendsto (P∘t∘ψ) atTop (𝓝[verticalStrip h] (P T)):=tendsto_nhdsWithin_iff.2
        ⟨hP.continuousAt.tendsto.comp hTL,Eventually.of_forall fun n=>by simpa [P,verticalStrip] using ht (ψ n)⟩
      have he:=tendsto_nhds_unique hZ ((A.holo.continuousOn _ hPT).tendsto.comp hPL)
      exact Or.inl ⟨P T,hEq.symm ▸ ⟨T,⟨hT0,hTh⟩,rfl⟩,he.symm⟩
  · rintro z (hz|hz)
    · exact subset_closure hz
    · rcases hz with hz|hz
      · exact hz.symm ▸ hlCl
      · exact (mem_singleton_iff.1 hz).symm ▸ huCl

/-- Every point of a true upper interval is approached from its
physical annular sector. -/
theorem actual_upper_interval_in_sector_closure {Ω K:Set ℂ} {R:ℂ→ℂ} {h a b:ℝ}
    (A:AnnularStripCover h (Ω\K) R) {Q:ℝ→ℂ}
    (hU:∀s:ℝ,Tendsto R (𝓝[verticalStrip h] ((h:ℂ)+(s:ℂ)*I)) (𝓝 (Q s))) :
    Q '' Ioo a b⊆closure (R '' cutSector h a b) := by
  rintro z ⟨s,hs,rfl⟩
  have hL:Tendsto (fun t:ℝ=>(t:ℂ)+(s:ℂ)*I) (𝓝[<] h) (𝓝[verticalStrip h] ((h:ℂ)+(s:ℂ)*I)):=by
    refine tendsto_nhdsWithin_iff.2 ⟨(show Continuous (fun t:ℝ=>(t:ℂ)+(s:ℂ)*I) by fun_prop).continuousAt.tendsto.comp nhdsWithin_le_nhds,?_⟩
    filter_upwards [Ioo_mem_nhdsLT A.pos] with t ht
    simpa [verticalStrip] using ht
  refine mem_closure_of_tendsto ((hU s).comp hL) ?_
  filter_upwards [Ioo_mem_nhdsLT A.pos] with t ht
  exact ⟨((t:ℂ)+(s:ℂ)*I),⟨by simpa [verticalStrip] using ht,by simpa using hs⟩,rfl⟩

/-- Conversely the true sector has no additional upper boundary
trace outside its closed upper interval. Compactness and exact
actual upper limiting chart prove this, not inner local connectivity. -/
theorem actual_sector_upper_closure {Ω K:Set ℂ} {R:ℂ→ℂ} {h a b:ℝ}
    (A:AnnularStripCover h (Ω\K) R) (hΩ:IsOpen Ω) (hK:IsCompact K) (hKU:K⊆Ω)
    (hLow:∀O∈𝓝ˢ K,∃ε>0,∀z∈verticalStrip h,z.re<ε→R z∈O)
    {Q:ℝ→ℂ} (hU:∀s:ℝ,Tendsto R (𝓝[verticalStrip h] ((h:ℂ)+(s:ℂ)*I)) (𝓝 (Q s))) :
    closure (R '' cutSector h a b)∩frontier Ω⊆Q '' Icc a b := by
  rintro z ⟨hz,hzF⟩
  obtain ⟨y,hy,hY⟩:=mem_closure_iff_seq_limit.1 hz
  choose w hw he using hy
  have hM(n:ℕ):w n∈Icc 0 h ×ℂ Icc a b:=
    mem_reProdIm.2 ⟨⟨(hw n).1.1.le,(hw n).1.2.le⟩,Ioo_subset_Icc_self (hw n).2⟩
  obtain ⟨u,hu,ψ,hψ,hlim⟩:=(isCompact_Icc.reProdIm isCompact_Icc : IsCompact (Icc 0 h ×ℂ Icc a b)).tendsto_subseq hM
  have hRE: u.re=h:=by
    by_contra hne
    have ht:u.re<h:=lt_of_le_of_ne (mem_reProdIm.1 hu).1.2 hne
    let k:ℝ:=(u.re+h)/2
    have hk:k<h:=by dsimp [k];linarith
    obtain ⟨C,hCc,hCU,hC⟩:=FilledCoverWidth.compact_image_below_upper A.pos hk hΩ hK hKU
      A.holo.continuousOn (fun _ hw=>(A.maps hw).1) A.period
      (fun O hO hKO=>hLow O (hO.mem_nhdsSet.mpr hKO))
    have hWlim:Tendsto (fun n=>(w (ψ n)).re) atTop (𝓝 u.re):=continuous_re.continuousAt.tendsto.comp hlim
    have hEvent:∀ᶠ n in atTop,y (ψ n)∈C:=by
      filter_upwards [hWlim.eventually (gt_mem_nhds (show u.re<k by dsimp [k];linarith))] with n hn
      exact he (ψ n) ▸ hC _ (hw (ψ n)).1 hn.le
    have hzC:=hCc.isClosed.mem_of_tendsto (hY.comp hψ.tendsto_atTop) hEvent
    exact (show z∉Ω by rw [hΩ.frontier_eq] at hzF;exact hzF.2) (hCU hzC)
  have hUeq:u=(h:ℂ)+(u.im:ℂ)*I:=by apply Complex.ext <;> simp [hRE]
  have hWL:Tendsto (w∘ψ) atTop (𝓝[verticalStrip h] ((h:ℂ)+(u.im:ℂ)*I)):=tendsto_nhdsWithin_iff.2
    ⟨hUeq ▸ hlim,Eventually.of_forall fun n=>(hw (ψ n)).1⟩
  have hzQ:z=Q u.im:=by
    apply tendsto_nhds_unique (hY.comp hψ.tendsto_atTop)
    exact ((hU u.im).comp hWL).congr' (Eventually.of_forall fun n=>he (ψ n))
  exact ⟨u.im,(mem_reProdIm.1 hu).2,hzQ.symm⟩

end GeneralMultibrot.ActualAnnularCutClosures
