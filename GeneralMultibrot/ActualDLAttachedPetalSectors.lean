/-
Actual value-petal complement sector attachment. Retains the minimal
first exit (adapted from the existing checked actual strip proof),
then pulls the genuine c-free excluded sector back through every
intermediate actual boundary. The pulled vertex is a true survivor,
not an arbitrarily chosen postcritical preimage.
-/
module
public import GeneralMultibrot.ActualDLActualTree
public import GeneralMultibrot.ActualDLCompactInverseChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLActualTree
open GeneralMultibrot.ActualDLStripFirstExit GeneralMultibrot.ActualDLSectorPullbacks
open GeneralMultibrot.ActualDLCompactInverseChain GeneralMultibrot.ActualCompleteRawStrip
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRawStripNesting
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.CutTopology
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualMarkedRayCuts GeneralMultibrot.ActualOldCriticalGate
namespace GeneralMultibrot.ActualDLAttachedPetalSectors
set_option maxHeartbeats 2300000

theorem actual_marked_strip_minimal_first_exit {d n:ℕ}(hd:2≤d){c y:ℂ}(hc:c∈multibrotSet d)
    {A B H:ℝ}(hH:0<H){K W:Set ℂ}(M:MarkedStrip hd c n y A B H K W)
    (hSurv:K={z:ℂ|∀j:ℕ,((criticalIter d c)^[n])^[j] z∈closure W})
    (hMaps:MapsTo ((criticalIter d c)^[n]) W (inside hd c y A B))
    {z:ℂ}(hz:z∈W)(hzK:z∈filledJuliaSet d c)(hNo:z∉K):
    ∃r:ℕ,0<r∧(∀i<r,((criticalIter d c)^[n])^[i] z∈W)∧∃j:Fin d,
      ((criticalIter d c)^[n])^[r] z∈inside hd c y A B∧
      ((criticalIter d c)^[n])^[r] z∈outside hd c (M.x j) (M.L j) (M.R j):=by
  classical
  let F:=(criticalIter d c)^[n]
  have hGlob:MapsTo (criticalIter d c) (filledJuliaSet d c) (filledJuliaSet d c):=
    fun w hw=>by rwa[←preimage_filledJuliaSet hd c] at hw
  have hFill:∀r:ℕ,F^[r] z∈filledJuliaSet d c:=fun r=>(hGlob.iterate n |>.iterate r) hzK
  have hEx:∃r:ℕ,F^[r] z∉closure W:=by
    by_contra! h
    exact hNo (hSurv.symm ▸ h)
  let r:=Nat.find hEx
  have hr:F^[r] z∉closure W:=Nat.find_spec hEx
  have hPrev:∀i<r,F^[i] z∈closure W:=fun i hi=>not_not.1 (Nat.find_min hEx hi)
  have hr0:0<r:=by
    by_contra! h
    have he:r=0:=by omega
    rw[he,iterate_zero,id_eq] at hr
    exact hr (subset_closure hz)
  have hBack:∀i<r,F^[i] z∈K→z∈K:=by
    intro i hi hK
    rw[hSurv] at hK ⊢
    intro j
    by_cases hj:j<r
    · exact hPrev j hj
    · have hji:i≤j:=by omega
      have he:F^[j] z=F^[j-i] (F^[i] z):=by rw[←iterate_add_apply,Nat.sub_add_cancel hji]
      rw[he]
      exact hK (j-i)
  have hOpen:∀i<r,F^[i] z∈W:=by
    intro i hi
    by_contra h
    have hB:=actual_marked_strip_filled_boundary hd hc hH M
      ⟨⟨hPrev i hi,h⟩,hFill i⟩
    have hSub:range M.x⊆K:=fun w hw=>by rw[M.filled_fiber] at hw;exact hw.1
    exact hNo (hBack i hi (hSub hB))
  have hS:F^[r] z∈inside hd c y A B:=by
    have h:=hMaps (hOpen (r-1) (by omega))
    change F (F^[r-1] z)∈inside hd c y A B at h
    rw[←iterate_succ_apply' F (r-1) z,show (r-1).succ=r by omega] at h
    exact h
  have hSome:∃j:Fin d,F^[r] z∉inside hd c (M.x j) (M.L j) (M.R j):=by
    by_contra! h
    apply hr
    apply subset_closure
    rw[M.exact_source]
    refine ⟨?_,mem_iInter.2 h⟩
    change greenPotential d c (F^[r] z)<H/(d:ℝ)^n
    rw[greenPotential_zero_of_mem_filled hd (hFill r)]
    positivity
  obtain ⟨j,hj⟩:=hSome
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,M.L j)) (𝓝[>] 0) (𝓝 (M.x j)):=by
    simp only [physicalStrip_eq_angle_ray];exact (M.pair_gap j).1.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,M.R j)) (𝓝[>] 0) (𝓝 (M.x j)):=by
    simp only [physicalStrip_eq_angle_ray];exact (M.pair_gap j).1.2.1
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have hCut:F^[r] z∉cut hd c (M.x j) (M.L j) (M.R j):=by
    intro he
    have hh:F^[r] z∈filledJuliaSet d c∩cut hd c (M.x j) (M.L j) (M.R j):=⟨hFill r,he⟩
    rw[show filledJuliaSet d c∩cut hd c (M.x j) (M.L j) (M.R j)={M.x j} from hLine.2] at hh
    have hIn:M.x j∈range M.x:=mem_range_self j
    rw[M.boundary_fiber] at hIn
    exact hr (hh.symm ▸ hIn.1)
  obtain ⟨_,_,_,hCov,_,_⟩:=dynamical_ray_pair_two_components hd hc (M.pair_gap j).1.2.2.1
    (M.pair_gap j).2 hAL hBL
  have hBoth:F^[r] z∈inside hd c (M.x j) (M.L j) (M.R j)∪outside hd c (M.x j) (M.L j) (M.R j):=
    hCov.symm ▸ hCut
  exact ⟨r,hr0,hOpen,j,hS,hBoth.resolve_left hj⟩

/-- Every point of the global filled set outside the actual value
petal belongs to a genuine open ray sector disjoint from the whole
petal, whose boundary vertex lies in that petal. This is the exact
one-petal part of DL (2.0), without local connectivity. -/
theorem actual_value_petal_attaching_sectors {d n:ℕ}{hd:2≤d}{c y:ℂ}{A B:ℝ}{K:Set ℂ}
    (hc:c∈multibrotSet d)(G:Level (n:=n) hd c y A B K):
    ∀z∈filledJuliaSet d c\K,∃x∈K,(∃m:ℕ,(criticalIter d c)^[m] x=y)∧
      ∃P Q:ℝ,P<Q∧Q<P+1∧
      P∈landingAngles d hd c x∧Q∈landingAngles d hd c x∧
      z∈inside hd c x P Q∧Disjoint K (inside hd c x P Q)∧
      closure (inside hd c x P Q)∩K={x}:=by
  let f:=criticalIter d c
  let F:=f^[n]
  let M:=G.M (base G)
  let W:=G.W (base G)
  have hPos:n>0:=G.pos
  have hW:W={z|greenPotential d c z<1/(d:ℝ)^n}∩⋂j,inside hd c (M.x j) (M.L j) (M.R j):=by
    have h:=M.exact_source
    change W={z|greenPotential d c z<1/(d:ℝ)^(n-(base G).val)}∩⋂j,inside hd c (M.x j) (M.L j) (M.R j) at h
    rw[show (d:ℝ)^(n-(base G).val)=(d:ℝ)^n by simp[base]] at h
    exact h
  have hMx(j:Fin d):M.x j∈K:=by
    have h:M.x j∈{z|z∈f^[ (base G).val] ''K∧f^[n-(base G).val] z=y}:=M.filled_fiber ▸ mem_range_self j
    simpa only[base,iterate_zero,image_id] using h.1
  have hDis(j:Fin d):Disjoint K (outside hd c (M.x j) (M.L j) (M.R j)):=by
    have hOpp:outside hd c (M.x j) (M.L j) (M.R j)=(closure (inside hd c (M.x j) (M.L j) (M.R j)))ᶜ:=by
      exact (opposite_sector_eq hd c _ _ _).symm.trans
        (opposite_sector_compl_closure hd hc (M.pair_gap j).1.2.2.1 (M.pair_gap j).2 (M.pair_gap j).1.1 (M.pair_gap j).1.2.1)
    refine disjoint_left.2 ?_
    intro z hz hz'
    apply (hOpp ▸ hz')
    apply closure_mono (show W⊆inside hd c (M.x j) (M.L j) (M.R j) from by
      intro w hw;rw[hW] at hw;exact mem_iInter.1 hw.2 j)
    exact M.filled_capture (by simpa only[base,iterate_zero,image_id] using hz)
  have hFinish {x:ℂ}(hx:x∈K){P Q:ℝ}(hPQ:P<Q)(hQ1:Q<P+1)
      (hP:P∈landingAngles d hd c x)(hQ:Q∈landingAngles d hd c x)
      (hD:Disjoint K (inside hd c x P Q)):
      closure (inside hd c x P Q)∩K={x}:=by
    have hE:=actual_closed_filled_sector hd hc hPQ hQ1 hP hQ
    ext w;constructor
    · rintro ⟨hw,hwK⟩
      have h:=hE ▸ (show w∈closure (inside hd c x P Q)∩filledJuliaSet d c from ⟨hw,G.global hwK⟩)
      exact h.elim (fun h=>(disjoint_left.1 hD hwK h.1).elim) id
    · intro hw
      have he:w=x:=mem_singleton_iff.1 hw
      subst w
      have hh:x∈closure (inside hd c x P Q)∩filledJuliaSet d c:=hE.symm ▸ Or.inr (mem_singleton x)
      exact ⟨hh.1,hx⟩
  intro z hz
  by_cases hzW:z∈W
  · have hMaps:MapsTo (f^[n-(base G).val]) W (inside hd c y A B):=Level.maps_sector G (base G)
    have hSurv:f^[ (base G).val] ''K={z:ℂ|∀j:ℕ,(f^[n-(base G).val])^[j] z∈closure W}:=by
      simp only[base,Nat.sub_zero,iterate_zero,image_id]
      exact G.survivor
    obtain ⟨r,hr,hPrev,j,hrS,hrOut⟩:=actual_marked_strip_minimal_first_exit hd hc one_pos M
      hSurv hMaps hzW hz.1 (by simpa only[base,iterate_zero,image_id] using hz.2)
    change ∀i<r,(f^[n-(base G).val])^[i] z∈W at hPrev
    change (f^[n-(base G).val])^[r] z∈inside hd c y A B at hrS
    change (f^[n-(base G).val])^[r] z∈outside hd c (M.x j) (M.L j) (M.R j) at hrOut
    -- f^[n - base] and F are definitionally equal, keep dependent
    -- strip mark indices fixed rather than rewriting all n occurrences.
    have hPrevF:∀i<r,F^[i] z∈W:=by intro i hi;exact hPrev i hi
    have hrSF:F^[r] z∈inside hd c y A B:=hrS
    have hrOutF:F^[r] z∈outside hd c (M.x j) (M.L j) (M.R j):=hrOut
    obtain ⟨j₀,hj₀,hEq0,hOff⟩:=actual_forbidden_base_sectors hc G
    have hNe:j≠j₀:=by
      intro he;subst j
      have h:outside hd c (M.x j₀) (M.L j₀) (M.R j₀)=(closure (inside hd c (M.x j₀) (M.L j₀) (M.R j₀)))ᶜ:=
        (opposite_sector_eq hd c _ _ _).symm.trans
        (opposite_sector_compl_closure hd hc (M.pair_gap j₀).1.2.2.1 (M.pair_gap j₀).2
          (M.pair_gap j₀).1.1 (M.pair_gap j₀).1.2.1)
      change inside hd c (M.x j₀) (M.L j₀) (M.R j₀)=inside hd c y A B at hEq0
      rw[hEq0] at h
      exact (h ▸ hrOutF) (subset_closure hrSF)
    let P:=M.R j
    let Q:=M.L j+1
    have hPQ:P<Q:=(M.pair_gap j).2
    have hQ1:Q<P+1:=by dsimp[P,Q];linarith[(M.pair_gap j).1.2.2.1]
    have hP:P∈landingAngles d hd c (M.x j):=(M.pair_gap j).1.2.1
    have hQ:Q∈landingAngles d hd c (M.x j):=by simpa only[Int.cast_one] using landingAngles_add_int (M.pair_gap j).1.1 (1:ℤ)
    have hOpp:inside hd c (M.x j) P Q=outside hd c (M.x j) (M.L j) (M.R j):=opposite_sector_eq hd c _ _ _
    have hCrit:∀s:ℕ,f^[s] c∉inside hd c (M.x j) P Q:=by
      intro s;rw[hOpp];exact (hOff j hNe).2.1 c G.critical s
    have hRz:f^[n*r] z∈inside hd c (M.x j) P Q:=by
      rw[hOpp,iterate_mul]
      exact hrOutF
    obtain ⟨x,l,hx,hL,hR,hzU,hBij⟩:=actual_sector_iterated_pullback_at_point hd hc hPQ hQ1 hP hQ
      hCrit (hOff j hNe).2.2 (n*r) z hRz
    let α:ℝ:=(P+(l:ℝ))/(d:ℝ)^(n*r)
    let β:ℝ:=(Q+(l:ℝ))/(d:ℝ)^(n*r)
    let U:=inside hd c x α β
    have hαβ:α<β:=(div_lt_div_iff_of_pos_right (by positivity)).2 (by linarith)
    have hβ1:β<α+1:=by
      have hD:1≤(d:ℝ)^(n*r):=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
      have hQP:Q-P<1:=by linarith
      have he:(Q-P)/(d:ℝ)^(n*r)<1:=(div_lt_one (by positivity)).2 (hQP.trans_le hD)
      have hdiff:β-α=(Q-P)/(d:ℝ)^(n*r):=by dsimp[α,β];rw[←sub_div];congr 1;ring
      linarith
    have hxCl:=actual_closed_filled_sector hd hc hαβ hβ1 hL hR
    have hxU:x∈closure U∩filledJuliaSet d c:=hxCl.symm ▸ Or.inr (mem_singleton _)
    have hNoU:Disjoint K U:=disjoint_left.2 (fun w hw hwU=> (hOff j hNe).2.1 w hw (n*r) (hOpp ▸ hBij.mapsTo hwU))
    have hxPrev(i:ℕ)(hi:i<r):F^[i] x∈closure W:=by
      let V:=F^[i] ''U
      have hFc:Continuous (F^[i]):=by rw[←iterate_mul];exact return_continuous d c _
      have hV:IsPreconnected V:=isPreconnected_connectedComponentIn.image _ hFc.continuousOn
      have hzV:F^[i] z∈V:=mem_image_of_mem _ hzU
      have hzW:F^[i] z∈W:=hPrevF i hi
      have hMap:MapsTo (f^[n*(r-i)]) V (inside hd c (M.x j) P Q):=by
        rintro _ ⟨w,hw,rfl⟩
        change f^[n*(r-i)] (F^[i] w)∈_
        have hIter:F^[i]=f^[n*i]:=(iterate_mul f n i).symm
        rw[hIter,←iterate_add_apply,←Nat.mul_add,Nat.sub_add_cancel hi.le]
        exact hBij.mapsTo hw
      have hIn(t:Fin d):V⊆inside hd c (M.x t) (M.L t) (M.R t):=by
        have hAvoid:V⊆(cut hd c (M.x t) (M.L t) (M.R t))ᶜ:=by
          intro w hw hwCut
          have hxt:f^[n] (M.x t)=y:=by
            have h:M.x t∈{z|z∈closure W∧f^[n-(base G).val] z=y}:=M.boundary_fiber ▸ mem_range_self t
            simpa only[base,Nat.sub_zero] using h.2
          have hPow:=M.pair_power t
          simp only[base,Nat.sub_zero] at hPow
          have hEq:n*(r-i)=n+(r-i-1)*n:=by
            calc
              n*(r-i)=n*((r-i-1)+1):=by congr 1;omega
              _=n+(r-i-1)*n:=by rw[Nat.mul_add,mul_one,Nat.mul_comm n (r-i-1),Nat.add_comm]
          have hStar:=actual_old_boundary_pair_return_maps_star (n:=n) (k:=(r-i-1)*n)
            hd hc G.gap.1 G.gap.2.1 hxt hPow hwCut
          obtain ⟨u,hu,huRay⟩:=mem_iUnion₂.1 hStar
          obtain ⟨θ,hθ⟩:=exists_real_angle hu.1
          have hLand:θ∈landingAngles d hd c (orbitPoint d c y ((r-i-1)*n)):=by
            change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle θ)) _ _
            rw[hθ];exact hu.2
          have hRay:f^[n+(r-i-1)*n] w∈actualClosedRay hd c θ (orbitPoint d c y ((r-i-1)*n)):=by
            rw[closedRay_phase_eq,hθ];exact huRay
          exact disjoint_left.1 (G.avoid ((r-i-1)*n) θ hLand) hRay
            ((hOff j hNe).1 (hOpp ▸ (hEq ▸ hMap hw)))
        have hWz:=hW ▸ hzW
        have hEq:inside hd c (M.x t) (M.L t) (M.R t)=connectedComponentIn (cut hd c (M.x t) (M.L t) (M.R t))ᶜ (F^[i] z):=
          connectedComponentIn_eq (mem_iInter.1 hWz.2 t)
        rw[hEq]
        exact hV.subset_connectedComponentIn hzV hAvoid
      have hxV:F^[i] x∈closure V:=mem_closure_image hFc.continuousAt hxU.1
      have hxF:F^[i] x∈filledJuliaSet d c:=by
        change x∈(F^[i])⁻¹'filledJuliaSet d c
        rw[←iterate_mul,iterate_filled_preimage hd c (n*i)]
        exact hxU.2
      have hCap:IsOpen {w:ℂ|greenPotential d c w<1/(d:ℝ)^n}:=
        isOpen_lt ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const
      have hxCap:F^[i] x∈{w:ℂ|greenPotential d c w<1/(d:ℝ)^n}:=by
        rw[mem_setOf_eq,greenPotential_zero_of_mem_filled hd hxF];positivity
      have hMem:F^[i] x∈closure (V∩{w:ℂ|greenPotential d c w<1/(d:ℝ)^n}):=
        mem_closure_iff_nhds.2 (by
          intro U' hU'
          obtain ⟨w,hw,hwV⟩:=mem_closure_iff_nhds.1 hxV _ (inter_mem hU' (hCap.mem_nhds hxCap))
          exact ⟨w,hw.1,hwV,hw.2⟩)
      apply closure_mono (show V∩{w:ℂ|greenPotential d c w<1/(d:ℝ)^n}⊆W from by
        intro w hw;rw[hW];exact ⟨hw.2,mem_iInter.2 (fun t=>hIn t hw.1)⟩) hMem
    have hxK:x∈K:=by
      rw[G.survivor]
      intro i
      by_cases hi:i<r
      · exact hxPrev i hi
      · have he:F^[i] x=F^[i-r] (M.x j):=by
          have h0:F^[r] x=M.x j:=by rw[←iterate_mul];exact hx
          have hri : r ≤ i := by omega
          rw[←h0,←iterate_add_apply,Nat.sub_add_cancel hri]
        rw[he]
        exact M.filled_capture (by simpa only[base,iterate_zero,image_id] using G.invariant.iterate _ (hMx j))
    have hMxy:f^[n] (M.x j)=y:=by
      have h:M.x j∈{z|z∈closure W∧f^[n-(base G).val] z=y}:=M.boundary_fiber ▸ mem_range_self j
      simpa only[base,Nat.sub_zero] using h.2
    have hxy:f^[n+n*r] x=y:=by rw[iterate_add_apply,hx,hMxy]
    exact ⟨x,hxK,⟨n+n*r,hxy⟩,α,β,hαβ,hβ1,hL,hR,hzU,hNoU,hFinish hxK hαβ hβ1 hL hR hNoU⟩
  · have hSome:∃j:Fin d,z∉inside hd c (M.x j) (M.L j) (M.R j):=by
      by_contra! h
      apply hzW
      rw[hW]
      refine ⟨?_,mem_iInter.2 h⟩
      rw[mem_setOf_eq,greenPotential_zero_of_mem_filled hd hz.1];positivity
    obtain ⟨j,hj⟩:=hSome
    have hL:Tendsto (fun t=>physicalStrip hd c (t,M.L j)) (𝓝[>] 0) (𝓝 (M.x j)):=by simp only[physicalStrip_eq_angle_ray];exact (M.pair_gap j).1.1
    have hR:Tendsto (fun t=>physicalStrip hd c (t,M.R j)) (𝓝[>] 0) (𝓝 (M.x j)):=by simp only[physicalStrip_eq_angle_ray];exact (M.pair_gap j).1.2.1
    have hLine:=actual_closed_pair_line hd hc hL hR
    have hzCut:z∉cut hd c (M.x j) (M.L j) (M.R j):=by
      intro h
      have he:z=M.x j:=mem_singleton_iff.1 (hLine.2 ▸ (show z∈filledJuliaSet d c∩cut hd c (M.x j) (M.L j) (M.R j) from ⟨hz.1,h⟩))
      exact hz.2 (he.symm ▸ hMx j)
    have hCov:inside hd c (M.x j) (M.L j) (M.R j)∪outside hd c (M.x j) (M.L j) (M.R j)=(cut hd c (M.x j) (M.L j) (M.R j))ᶜ:=
      (dynamical_ray_pair_two_components hd hc (M.pair_gap j).1.2.2.1 (M.pair_gap j).2 hL hR).2.2.2.1
    have hzBoth:z∈inside hd c (M.x j) (M.L j) (M.R j)∪outside hd c (M.x j) (M.L j) (M.R j):=by rw[hCov];exact hzCut
    have hzOut:=hzBoth.resolve_left hj
    have hOpp:inside hd c (M.x j) (M.R j) (M.L j+1)=outside hd c (M.x j) (M.L j) (M.R j):=opposite_sector_eq hd c _ _ _
    have hPQ:M.R j<M.L j+1:=(M.pair_gap j).2
    have hQ1:M.L j+1<M.R j+1:=by linarith[(M.pair_gap j).1.2.2.1]
    have hP':M.R j∈landingAngles d hd c (M.x j):=(M.pair_gap j).1.2.1
    have hQ':M.L j+1∈landingAngles d hd c (M.x j):=by simpa only[Int.cast_one] using landingAngles_add_int (M.pair_gap j).1.1 (1:ℤ)
    have hMxy:f^[n] (M.x j)=y:=by
      have h:M.x j∈{z|z∈closure W∧f^[n-(base G).val] z=y}:=M.boundary_fiber ▸ mem_range_self j
      simpa only[base,Nat.sub_zero] using h.2
    exact ⟨M.x j,hMx j,⟨n,hMxy⟩,M.R j,M.L j+1,hPQ,hQ1,hP',hQ',hOpp.symm ▸ hzOut,hOpp.symm ▸ hDis j,
      hFinish (hMx j) hPQ hQ1 hP' hQ' (hOpp.symm ▸ hDis j)⟩

end GeneralMultibrot.ActualDLAttachedPetalSectors
