/-  A genuine full critical preimage end, not the smaller periodic
flower, has inverse-height at most d times the target width.
The d-fold horizontal loop closes by the actual dth-root monodromy;
properness sends its low approach to the entire true preimage hole. -/
module
public import GeneralMultibrot.ActualGRNoncriticalPeripheralWidth
public import GeneralMultibrot.ActualPrimitiveOuterWidth
public import GeneralMultibrot.ActualB13EnlargedPeripheralHeight
public import GeneralMultibrot.PrimitiveActualOneStepSheets
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.PrimitiveActualOneStepSheets GeneralMultibrot.ActualPrimitiveOuterWidth
open GeneralMultibrot.BoundedLocalBranches GeneralMultibrot.ActualFineIslandLocalDegree
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4500000

private theorem actual_B13_fine_root_local_inj {d:ℕ}(hd:2≤d)(c:ℂ){x:ℂ}(hx:x≠0):
    ∃ V:Set ℂ,IsOpen V∧x∈V∧InjOn (criticalIter d c) V:=by
  have hf:DifferentiableOn ℂ (criticalIter d c) univ:=
    fun z _=>(hasDerivAt_criticalIter d c z).differentiableAt.differentiableWithinAt
  have hne:deriv (criticalIter d c) x≠0:=by
    rw[(hasDerivAt_criticalIter d c x).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ hx)
  have H:=((hf.analyticAt (isOpen_univ.mem_nhds (mem_univ x))).hasStrictDerivAt).hasStrictFDerivAt_equiv hne
  let V:=(H.toOpenPartialHomeomorph (criticalIter d c)).source
  exact ⟨V,(H.toOpenPartialHomeomorph _).open_source,H.mem_toOpenPartialHomeomorph_source,(H.toOpenPartialHomeomorph _).injOn⟩

theorem actual_full_critical_preimage_peripheral_height {d:ℕ}(hd:2≤d)(c:ℂ)
    {K L Y X:Set ℂ}(hK:(criticalIter d c)⁻¹'L=K)(hX:(criticalIter d c)⁻¹'Y=X)(hAvoid:c∉Y)
    {φ θ P Q:ℂ→ℂ}{h k:ℝ}
    (A:UniversalEnd X (𝓝ˢ K) φ P h)(B:UniversalEnd Y (𝓝ˢ L) θ Q k):
    k/(d:ℝ)≤h:=by
  let f:=criticalIter d c
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hdC:(d:ℂ)≠0:=by exact_mod_cast (show d≠0 by omega)
  let z₀:ℂ:=(k/2:ℝ)*I
  have hz₀:z₀∈S k:=by simp[z₀,S,B.af.h_pos]
  have hSc:IsSimplyConnected (S k):=(convex_S k).isSimplyConnected ⟨z₀,hz₀⟩
  obtain ⟨L₀,Ld,Lexp⟩:=holomorphic_log (isOpen_S k) hSc (B.af.diff.sub_const c)
    (fun z hz=>sub_ne_zero.2 (fun he=>hAvoid (he ▸ B.af.maps hz)))
  let g:ℂ→ℂ:=fun z=>exp (L₀ z/(d:ℂ))
  have gd:DifferentiableOn ℂ g (S k):=(Ld.div_const (d:ℂ)).cexp
  have hPow(z:ℂ)(hz:z∈S k):g z^d=Q z-c:=by
    dsimp[g]
    rw[←exp_nat_mul,show (d:ℂ)*(L₀ z/(d:ℂ))=L₀ z by field_simp,Lexp z hz]
  have hg(z:ℂ)(hz:z∈S k):f (g z)=Q z:=by
    change g z^d+c=Q z
    rw[hPow z hz,sub_add_cancel]
  have hgN(z:ℂ):g z≠0:=exp_ne_zero _
  have hShift:MapsTo (fun z:ℂ=>z+1) (S k) (S k):=fun z hz=>by simpa[S] using hz
  let ω:=g (z₀+1)/g z₀
  have hω:ω^d=1:=by
    dsimp[ω]
    rw[div_pow,hPow _ (hShift hz₀),hPow _ hz₀,B.af.period _ hz₀]
    exact div_self (sub_ne_zero.2 (fun he=>hAvoid (he ▸ B.af.maps hz₀)))
  have hOne:g (z₀+1)=ω*g z₀:=by dsimp[ω];rw[div_mul_cancel₀ _ (hgN z₀)]
  have hShiftg:∀z∈S k,g (z+1)=ω*g z:=
    CanonicalIdeal.local_lift_eq (convex_S k).isPreconnected (gd.continuousOn.comp (by fun_prop) hShift)
      (gd.continuousOn.const_mul ω)
      (fun z hz=>actual_B13_fine_root_local_inj hd c (hgN _))
      (fun z hz=>by
        change f (g (z+1))=f (ω*g z)
        rw[hg _ (hShift hz),B.af.period _ hz]
        change Q z=(ω*g z)^d+c
        rw[mul_pow,hω,one_mul,hPow _ hz,sub_add_cancel]) hz₀ hOne
  have hIter(z:ℂ)(hz:z∈S k)(n:ℕ):g (z+(n:ℂ))=ω^n*g z:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      have hzN:z+(n:ℂ)∈S k:=by simp[S,hz.1,hz.2]
      rw[Nat.cast_succ,←add_assoc,hShiftg _ hzN,ih,pow_succ]
      ring
  have hPeriod(z:ℂ)(hz:z∈S k):g (z+d)=g z:=by simpa only[hω,one_mul] using hIter z hz d
  let F:ℂ→ℂ:=fun z=>g ((d:ℂ)*z)
  have hScale:MapsTo (fun z:ℂ=>(d:ℂ)*z) (S (k/(d:ℝ))) (S k):=by
    intro z hz
    change 0<((d:ℂ)*z).im∧((d:ℂ)*z).im<k
    simp only[mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero]
    exact ⟨mul_pos hdR hz.1,by simpa only[mul_comm] using (lt_div_iff₀ hdR).1 hz.2⟩
  have hFd:DifferentiableOn ℂ F (S (k/(d:ℝ))):=gd.comp (by fun_prop) hScale
  have hFm:MapsTo F (S (k/(d:ℝ))) X:=by
    intro z hz
    rw[←hX]
    change f (g ((d:ℂ)*z))∈Y
    rw[hg _ (hScale hz)]
    exact B.af.maps (hScale hz)
  have hFp:∀z∈S (k/(d:ℝ)),F (z+1)=F z:=by
    intro z hz
    dsimp[F]
    rw[mul_add,mul_one,hPeriod _ (hScale hz)]
  have hEnd:∀W∈𝓝ˢ K,∃ε>0,∀z∈S (k/(d:ℝ)),z.im<ε→F z∈W:=by
    intro W hW
    let O:=(f '' (interior W)ᶜ)ᶜ
    have hProper:=actual_criticalIter_proper hd c
    have hOo:IsOpen O:=(hProper.isClosedMap _ isOpen_interior.isClosed_compl).isOpen_compl
    have hLO:L⊆O:=by
      intro w hw
      rintro ⟨z,hz,rfl⟩
      have hzK:z∈K:=hK ▸ (show z∈f⁻¹'L from hw)
      exact hz (mem_interior_iff_mem_nhds.2 (mem_nhdsSet_iff_forall.1 hW z hzK))
    obtain ⟨δ,hδ,hLow⟩:=B.af.low O (hOo.mem_nhdsSet.mpr hLO)
    refine ⟨δ/(d:ℝ),div_pos hδ hdR,?_⟩
    intro z hz hzi
    have hIm:((d:ℂ)*z).im<δ:=by
      simp only[mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero]
      simpa only[mul_comm] using (lt_div_iff₀ hdR).1 hzi
    have hQ:=hLow _ (hScale hz) hIm
    apply interior_subset
    by_contra! hNot
    exact hQ ⟨F z,hNot,by exact hg _ (hScale hz)⟩
  exact actual_periodic_strip_lower_height (div_pos B.af.h_pos hdR) A.af A.onto hFd hFm hFp hEnd

end GeneralMultibrot.ActualNormalizedFilledEnd
