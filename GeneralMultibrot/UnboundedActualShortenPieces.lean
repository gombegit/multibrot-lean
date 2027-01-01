/- Physical strand and basin-link argument bounds from real Green
equipotentials and genuine marked unicritical phase charts. -/
module
public import GeneralMultibrot.UnboundedActualShortenNear
public import GeneralMultibrot.UnboundedShortenStrandGeometry
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate UpperHalfPlane ENNReal
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.UnboundedFiniteOrbitArea
namespace GeneralMultibrot.UnboundedShorten
variable [D:DynamicsDegree]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-- Every integer representative selects one actual finite center phase. -/
def phaseIndex (n:ℕ)(l:ℤ):ℕ:=l.toNat % n
lemma phaseIndex_lt {n:ℕ}(hn:0<n)(l:ℤ):phaseIndex n l<n:=Nat.mod_lt _ hn
lemma phaseIndex_nat {n j:ℕ}(hj:j<n):phaseIndex n (j:ℤ)=j:=by simp [phaseIndex,Nat.mod_eq_of_lt hj]

/-- Actual internal piece transport. The true disjoint open basin
disks give the GMap far bound for all phases other than the selected
one; the selected phase uses the honest internal modulus estimate. -/
theorem actual_good_basin {d n:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c n)
    {G:MarkedPhaseFamily d n c}{τ:ℕ}{K C₀ s δ ε₁ ε₂:ℝ}{g:ℕ→ℂ→ℂ}
    (H:PhysicalSetup d n c G τ K C₀ s δ ε₁ ε₂ g)
    {i:ℕ}(hi:i<n){z z':ℍ}(κ:Path z z'){ℓ ε:ℝ}(hℓ:0≤ℓ)
    (hv:eVariationOn κ univ≤ENNReal.ofReal ℓ)(hε:ε₁≤ε)(hε1:ε≤1/8)
    {J:Set ℤ}(hI:∀l∈J,phaseIndex n l=i→∀t,1-2*ε≤‖ee (κ t)‖)
    {P:ℂ→ℂ}{F:ℍ→ℂ}(hF:Continuous F)(hFB:∀v,‖F v‖<1)
    (hProj:∀v,P (F v)=G.H i (ee v)):
    Good {w|greenPotential d c w<(d:ℝ)^(-s)} (fun l=>g (phaseIndex n l)) P J
      (F z) (F z') (96*ε*ℓ):=by
  have hε0:0<ε:=H.e1.trans_le hε
  obtain ⟨B,hB⟩:=G.chart i hi.le
  have hBd:DifferentiableOn ℂ (G.H i) (ball 0 1):=hB.symm ▸ B.holo
  have hQ:Hol (fun v:ℍ=>G.H i (ee v)):=hol_of (g:=G.H i ∘ ee)
    (fun v=>(hBd.differentiableAt (isOpen_ball.mem_nhds (ee_mem v))).comp _ (differentiable_ee v))
    (fun _=>rfl)
  refine good_piece (q:=fun v:ℍ=>G.H i (ee v))
    (fun l _=>(H.maps _ (phaseIndex_lt hc.1 l)).diff)
    (fun l _=>(H.maps _ (phaseIndex_lt hc.1 l)).maps)
    hF hFB hQ hProj κ hℓ hv
    (fun t v _=>actual_phase_mem_green hd G hi (mem_ball_zero_iff.1 (ee_mem v)) s)
    hε0.le hε1 ?_
  intro l hl t
  let j:=phaseIndex n l
  have hj:j<n:=phaseIndex_lt hc.1 l
  have hδ:δ≤ε^2/4:=H.hδ.trans (by gcongr;exact H.e1.le)
  apply (H.maps j hj).far ε hε0 (by linarith) hδ
  · exact actual_phase_mem_green hd G hi (mem_ball_zero_iff.1 (ee_mem _)) s
  · intro b hb hEq
    have hb1:‖b‖<1:=by linarith
    by_cases hji:j=i
    · have he:G.H i b=G.H i (ee (κ t)):=by simpa [hji] using hEq
      have hBi:InjOn (G.H i) (ball 0 1):=hB.symm ▸ B.bijInner.injOn
      have heq:=hBi (mem_ball_zero_iff.2 hb1) (ee_mem _) he
      have hBound:=hI l hl hji t
      rw [←heq] at hBound
      linarith
    · exact actual_phase_disk_disjoint hd hc G hj hi hji hb1 (mem_ball_zero_iff.1 (ee_mem _)) hEq

/-- Actual near-strand pieces: from the physical two-neighborhood
room bound and the real inverse return, no artificial GMap far
estimate is supplied. -/
theorem actual_good_strand {d n:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c n)
    {G:MarkedPhaseFamily d n c}{τ:ℕ}{K C₀ s δ ε₁ ε₂:ℝ}{g:ℕ→ℂ→ℂ}
    (H:PhysicalSetup d n c G τ K C₀ s δ ε₁ ε₂ g)
    {m:ℕ}(hm:τ-1≤m){a b:ℍ}(γ:Path a b)
    (hv:eVariationOn γ univ≤ENNReal.ofReal (2*K))
    {z z':ℍ}{t t':unitInterval}(hz:dist z (γ t)<1)(hz':dist z' (γ t')<1)
    {P:ℂ→ℂ}{F:ℍ→ℂ}(hF:Continuous F)(hFB:∀v,‖F v‖<1)
    {q p:ℍ→ℂ}(hq:Hol q)(hProj:∀v,P (F v)=q v)
    (hReturn:∀v,(criticalIter d c)^[m*n] (q v)=p v)
    (hRoom:∀v,∀r:unitInterval,dist v (γ r)≤2→
      greenPotential d c (p v)≤C₀ ∧
      ∀j<n,∀b:ℂ,‖b‖<1→G.H j b=p v→Real.exp (-C₀)≤‖b‖):
    Good {w|greenPotential d c w<(d:ℝ)^(-s)} (fun l=>g (phaseIndex n l)) P univ
      (F z) (F z') (96*ε₁*(2*K+2)):=by
  obtain ⟨κ,hκ,hNear⟩:=near_path γ (by linarith [H.hK]:0≤2*K) hv hz hz'
  have hAt:∀v r,dist v (γ r)≤2→
      greenPotential d c (q v)<(d:ℝ)^(-s) ∧ ∀j<n,1-3*ε₁≤‖g j (q v)‖:=by
    intro v r hv
    obtain ⟨hGr,hRm⟩:=hRoom v r hv
    apply actual_shorten_far_of_return hd hc H hm (by rwa [hReturn])
    rw [hReturn];exact hRm
  refine good_piece (q:=q) (fun l _=>(H.maps _ (phaseIndex_lt hc.1 l)).diff)
    (fun l _=>(H.maps _ (phaseIndex_lt hc.1 l)).maps) hF hFB hq hProj κ
    (by linarith [H.hK]) hκ ?_ H.e1.le (H.e12.trans H.e2) ?_
  · intro r v hr
    obtain ⟨r',hr'⟩:=hNear r
    exact (hAt v r' (by linarith [dist_triangle v (κ r) (γ r')])).1
  · intro l _ r
    obtain ⟨r',hr'⟩:=hNear r
    exact (hAt (κ r) r' (by linarith)).2 _ (phaseIndex_lt hc.1 l)

end GeneralMultibrot.UnboundedShorten
