/-
General-degree actual DL pruning (pinned Kurik WvB's Tree, adapted
to all d marked boundary vertices; Apache-2.0).
Every removed piece of the filled continuum is an actual lifted
ray sector, not a formal combinatorial cylinder. All absolute phase
residues and the finite return congruences are retained.
-/
module
public import GeneralMultibrot.ActualDLLevel
public import GeneralMultibrot.ActualDLInvariantSectorPruning
public import GeneralMultibrot.ActualFixedSectorComplements
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDLStripFirstExit
open GeneralMultibrot.ActualDLInvariantSectorPruning GeneralMultibrot.ActualDLContinuumPruning
open GeneralMultibrot.ActualDLSectorPullbacks GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRawStripNesting
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualCompleteRawStrip
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.ActualDLActualTree
set_option maxHeartbeats 2800000

variable {d n:ℕ}{hd:2≤d}{c y:ℂ}{A B:ℝ}{K:Set ℂ}

def Tree (G:Level (n:=n) hd c y A B K)(m i₀:ℕ)(E:Set ℂ):Set ℂ:=
  {z|z∈E∧∀k:ℕ,∀i:Fin n, i.val%m=i₀%m →
    (criticalIter d c)^[k*m] z∉G.W i\((criticalIter d c)^[i.val] '' K)}

/-- Actual complete invariance of the global filled set under each
finite preimage. -/
theorem iterate_filled_preimage (hd:2≤d)(c:ℂ)(k:ℕ):
    ((criticalIter d c)^[k])⁻¹'filledJuliaSet d c=filledJuliaSet d c:=by
  induction k with
  | zero=> simp
  | succ k ih=>rw[iterate_succ,preimage_comp,ih,preimage_filledJuliaSet hd]

/-- Phase reduction modulo the true absolute return time. -/
theorem iterate_mem_phase_mod (G:Level (n:=n) hd c y A B K)
    {w:ℂ}(hw:w∈K)(j:ℕ):
    (criticalIter d c)^[j] w∈((criticalIter d c)^[j%n]) ''K:=by
  let f:=criticalIter d c
  have he:f^[j] w=f^[j%n] ((f^[n])^[j/n] w):=by
    rw[←iterate_mul,←iterate_add_apply,Nat.mod_add_div]
  rw[he]
  exact mem_image_of_mem _ (G.invariant.iterate _ hw)

/-- The full true orbit of every petal misses each of the genuinely
excluded (non-reserved) base sectors. The critical value belongs to
the base petal, so all such sectors avoid every positive critical
value; their boundary vertices are regular as well. -/
theorem actual_forbidden_base_sectors (hc:c∈multibrotSet d)(G:Level (n:=n) hd c y A B K):
    ∃j₀:Fin d, (G.M (base G)).x j₀=y ∧
      inside hd c ((G.M (base G)).x j₀) ((G.M (base G)).L j₀) ((G.M (base G)).R j₀)=inside hd c y A B ∧
      ∀j:Fin d, j≠j₀ →
        outside hd c ((G.M (base G)).x j) ((G.M (base G)).L j) ((G.M (base G)).R j)⊆inside hd c y A B ∧
        (∀w∈K,∀r:ℕ,(criticalIter d c)^[r] w∉outside hd c ((G.M (base G)).x j)
          ((G.M (base G)).L j) ((G.M (base G)).R j)) ∧
        (∀r:ℕ,(criticalIter d c)^[r] c≠(G.M (base G)).x j):=by
  let f:=criticalIter d c
  let M:=G.M (base G)
  let H:=inside hd c y A B
  obtain ⟨j₀,hj₀⟩:=G.reserved
  have hFj:∀j:Fin d,f^[n] (M.x j)=y:=by
    intro j
    have h:M.x j∈range M.x:=mem_range_self j
    rw[M.filled_fiber] at h
    exact h.2
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact G.gap.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact G.gap.2.1
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have hPart:K\{y}⊆H:=by
    intro w hw
    rcases CutTopology.closure_comp hLine.1 _ (G.closed_capture hw.1) with h|h
    · exact h
    · have he:w∈filledJuliaSet d c∩cut hd c y A B:=⟨G.global hw.1,h⟩
      rw[show filledJuliaSet d c∩cut hd c y A B={y} from hLine.2] at he
      exact (hw.2 he).elim
  have hE:=actual_nonreserved_excluded_sectors_inside hd hc M G.gap G.short hj₀
    (show ((f^[ (base G).val] '' K)\{y}).Nonempty by simpa [base] using G.nontrivial)
    (show (f^[ (base G).val] '' K)\{y}⊆H by simpa [base] using hPart)
  refine ⟨j₀,hj₀,hE.1,?_⟩
  intro j hj
  refine ⟨hE.2 j hj,?_,?_⟩
  · intro w hw r hB
    have hmod:=iterate_mem_phase_mod G hw r
    by_cases hr:r%n=0
    · have hwK:f^[r] w∈K:=by simpa [hr] using hmod
      have hzK:f^[r] w∈f^[ (base G).val] ''K:=by simpa [base] using hwK
      let x:=M.x j
      have he:f^[r] w≠x:=fun he=>connectedComponentIn_subset _ _ hB
        (show f^[r] w∈cut hd c x (M.L j) (M.R j) from by rw[he];exact Or.inl ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩)
      have hIn:=M.puncture_inward j ⟨hzK,he⟩
      have hALj:Tendsto (fun t=>physicalStrip hd c (t,M.L j)) (𝓝[>] 0) (𝓝 (M.x j)):=by
        simp only [physicalStrip_eq_angle_ray];exact (M.pair_gap j).1.1
      have hBLj:Tendsto (fun t=>physicalStrip hd c (t,M.R j)) (𝓝[>] 0) (𝓝 (M.x j)):=by
        simp only [physicalStrip_eq_angle_ray];exact (M.pair_gap j).1.2.1
      exact disjoint_left.1
        (dynamical_ray_pair_two_components hd hc (M.pair_gap j).1.2.2.1 (M.pair_gap j).2 hALj hBLj).2.2.1 hIn hB
    · exact disjoint_left.1 (G.nonvalue _ (Nat.pos_of_ne_zero hr) (Nat.mod_lt _ G.pos)) hmod (hE.2 j hj hB)
  · intro r he
    have ee:f^[n+r] c=y:=by rw[iterate_add_apply,he,hFj]
    exact G.avoidOrbit (n+r) ee

/-- All marked strips are subordinate to their true characteristic
value sector after the exact remaining absolute return time. -/
theorem Level.maps_sector (G:Level (n:=n) hd c y A B K)(i:Fin n):
    MapsTo ((criticalIter d c)^[n-i.val]) (G.W i) (inside hd c y A B):=by
  intro w hw
  have h:=G.raw i ▸ hw
  have he:w∈((criticalIter d c)^[n-i.val])⁻¹' (sectorBelow hd c A B 1 y):=connectedComponentIn_subset _ _ h
  exact he.1

/-- The lifted sector containing a genuinely bad point is removed in
its entirety relative to the global filled set. This is the precise
noncircular D_l incidence: no cut can be crossed by the image of the
connected lift, and no filled material escapes the strip cap. -/
theorem actual_bad_point_lift (hc:c∈multibrotSet d)(G:Level (n:=n) hd c y A B K)
    {m:ℕ}{i:Fin n}{k:ℕ}{z:ℂ}(hz: z∈filledJuliaSet d c)
    (hBad:(criticalIter d c)^[k*m] z∈G.W i\((criticalIter d c)^[i.val] '' K)):
    ∃(j:Fin d)(t:ℕ)(l:ℤ)(x:ℂ),
      let M:=G.M (base G)
      let U:=(M.R j+(l:ℝ))/(d:ℝ)^t
      let V:=(M.L j+1+(l:ℝ))/(d:ℝ)^t
      U∈landingAngles d hd c x∧V∈landingAngles d hd c x∧
      z∈inside hd c x U V∧
      inside hd c x U V∩filledJuliaSet d c⊆
        ((criticalIter d c)^[k*m])⁻¹'(G.W i\((criticalIter d c)^[i.val] ''K)):=by
  let f:=criticalIter d c
  let b:=base G
  let M:=G.M b
  obtain ⟨j₀,hj₀,hEq0,hOff⟩:=actual_forbidden_base_sectors hc G
  have hRawBad:=hBad.1
  rw[←G.image i] at hRawBad
  obtain ⟨w,hw,hew⟩:=hRawBad
  have hwJ:w∈filledJuliaSet d c:=by
    have hZ:f^[i.val] w∈filledJuliaSet d c:=by
      rw[hew]
      have hh:=hz
      rwa[←iterate_filled_preimage hd c (k*m)] at hh
    have ee:=show w∈f^[i.val] ⁻¹' filledJuliaSet d c from hZ
    rwa[iterate_filled_preimage hd c i.val] at ee
  have hwN:w∉K:=fun h=>hBad.2 ⟨w,h,hew⟩
  have hSurv:(f^[b.val] '' K)={z:ℂ|∀j:ℕ,(f^[n-b.val])^[j] z∈closure (G.W b)}:=by
    simpa [b,base] using G.survivor
  have hNoInc:w∉f^[b.val] ''K:=by simpa[b,base] using hwN
  have hWe:MapsTo (f^[n-b.val]) (G.W b) (inside hd c y A B):=Level.maps_sector G b
  obtain ⟨r,hr,j,hrS,hrOut⟩:=actual_marked_strip_first_exit hd hc one_pos M hSurv hWe hw hwJ hNoInc
  have hIter:((f^[n-b.val])^[r]) w=f^[n*r] w:=by simp [b,base,iterate_mul]
  rw[hIter] at hrS hrOut
  have hNe:j≠j₀:=by
    intro he
    subst j
    have h:=opposite_sector_compl_closure hd hc (M.pair_gap j₀).1.2.2.1 (M.pair_gap j₀).2
      (M.pair_gap j₀).1.1 (M.pair_gap j₀).1.2.1
    rw[opposite_sector_eq] at h
    change outside hd c (M.x j₀) (M.L j₀) (M.R j₀)=(closure (inside hd c (M.x j₀) (M.L j₀) (M.R j₀)))ᶜ at h
    rw[hEq0] at h
    exact (h ▸ hrOut) (subset_closure hrS)
  let t:=n-i.val+(r-1)*n+k*m
  have ht:n*r=i.val+(n-i.val+(r-1)*n):=by
    calc
      n*r=n*((r-1)+1):=by congr 1;omega
      _=n*(r-1)+n:=by rw[Nat.mul_add,mul_one]
      _=i.val+(n-i.val+(r-1)*n):=by
        rw[←Nat.add_assoc,Nat.add_sub_of_le i.isLt.le,Nat.mul_comm (r-1) n,Nat.add_comm]
  have hzt:f^[t] z=f^[n*r] w:=by
    rw[show t=(n-i.val+(r-1)*n)+k*m from rfl,iterate_add_apply,←hew,←iterate_add_apply,
      Nat.add_comm (n-i.val+(r-1)*n) i.val,←ht]
  let P:=M.R j
  let Q:=M.L j+1
  have hP: P∈landingAngles d hd c (M.x j):=(M.pair_gap j).1.2.1
  have hQ: Q∈landingAngles d hd c (M.x j):=by simpa using landingAngles_add_int (M.pair_gap j).1.1 1
  have hPQ:P<Q:=(M.pair_gap j).2
  have hQ1:Q<P+1:=by dsimp[P,Q];linarith[(M.pair_gap j).1.2.2.1]
  have hOpp:inside hd c (M.x j) P Q=outside hd c (M.x j) (M.L j) (M.R j):=opposite_sector_eq hd c _ _ _
  have hCrit:∀s:ℕ,f^[s] c∉inside hd c (M.x j) P Q:=by
    intro s
    rw[hOpp]
    exact (hOff j hNe).2.1 c G.critical s
  obtain ⟨x,l,hx,hL,hR,hzl,hBij⟩:=actual_sector_iterated_pullback_at_point hd hc hPQ hQ1 hP hQ
    hCrit (hOff j hNe).2.2 t z (by rw[hzt,hOpp];exact hrOut)
  let U:=inside hd c x ((P+(l:ℝ))/(d:ℝ)^t) ((Q+(l:ℝ))/(d:ℝ)^t)
  let N:=f^[k*m] '' U
  have hNS:IsPreconnected N:=isPreconnected_connectedComponentIn.image _ (return_continuous d c (k*m)).continuousOn
  have hNmap:MapsTo (f^[n-i.val+(r-1)*n]) N (outside hd c (M.x j) (M.L j) (M.R j)):=by
    rintro _ ⟨v,hv,rfl⟩
    rw[←iterate_add_apply,←hOpp]
    exact hBij.mapsTo hv
  have hSide(j':Fin d):N⊆(cut hd c ((G.M i).x j') ((G.M i).L j') ((G.M i).R j'))ᶜ:=by
    intro v hv hG
    have hxy:(f^[n-i.val]) ((G.M i).x j')=y:=by
      have h:(G.M i).x j'∈range (G.M i).x:=mem_range_self j'
      rw[(G.M i).boundary_fiber] at h
      exact h.2
    have hStar:=actual_old_boundary_pair_return_maps_star (n:=n-i.val) (k:=(r-1)*n)
      hd hc G.gap.1 G.gap.2.1 hxy ((G.M i).pair_power j') hG
    obtain ⟨u,hu,hRay⟩:=mem_iUnion₂.1 hStar
    obtain ⟨θ,hθ⟩:=exists_real_angle hu.1
    have hLand:θ∈landingAngles d hd c (orbitPoint d c y ((r-1)*n)):=by
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle θ)) _ _
      rw[hθ];exact hu.2
    have he:f^[n-i.val+(r-1)*n] v ∈ actualClosedRay hd c θ (orbitPoint d c y ((r-1)*n)):=by
      rw[closedRay_phase_eq,hθ];exact hRay
    exact disjoint_left.1 (G.avoid ((r-1)*n) θ hLand) he ((hOff j hNe).1 (hNmap hv))
  have hIn(j':Fin d):N⊆inside hd c ((G.M i).x j') ((G.M i).L j') ((G.M i).R j'):=by
    have hzN:f^[k*m] z∈N:=mem_image_of_mem _ hzl
    have hW:= (G.M i).exact_source ▸ hBad.1
    have hzIn:=mem_iInter.1 hW.2 j'
    have he:inside hd c ((G.M i).x j') ((G.M i).L j') ((G.M i).R j')=
      connectedComponentIn (cut hd c ((G.M i).x j') ((G.M i).L j') ((G.M i).R j'))ᶜ (f^[k*m] z):=
      connectedComponentIn_eq hzIn
    rw[he]
    exact hNS.subset_connectedComponentIn hzN (hSide j')
  refine ⟨j,t,l,x,hL,hR,hzl,?_⟩
  intro v hv
  have hVn:f^[k*m] v∈N:=mem_image_of_mem _ hv.1
  have hFv:f^[k*m] v∈filledJuliaSet d c:=by
    have h:=hv.2
    rwa[←iterate_filled_preimage hd c (k*m)] at h
  refine ⟨?_,?_⟩
  · rw[(G.M i).exact_source]
    have hcap:greenPotential d c (f^[k*m] v)<1/(d:ℝ)^(n-i.val):=by
      rw[greenPotential_zero_of_mem_filled hd hFv]
      positivity
    exact ⟨hcap,mem_iInter.2 fun j'=>hIn j' hVn⟩
  · intro hK
    obtain ⟨w',hw',he'⟩:=hK
    have h:=hNmap hVn
    rw[←he',←iterate_add_apply] at h
    rw[show (n-i.val+(r-1)*n)+i.val=n*r by
      rw[Nat.add_comm _ i.val];exact ht.symm] at h
    exact (hOff j hNe).2.1 w' hw' (n*r) h

/-- Actual petal material meets only its own residue strip. This is
a stronger exact statement than disjointness of neighboring symbolic
labels. -/
theorem actual_phase_strip_membership (G:Level (n:=n) hd c y A B K)
    (i:Fin n)(j:ℕ){w:ℂ}(hw:w∈K)
    (hW:(criticalIter d c)^[j] w∈G.W i):
    (criticalIter d c)^[j] w∈(criticalIter d c)^[i.val] ''K:=by
  let f:=criticalIter d c
  have hS:=Level.maps_sector G i hW
  rw[←iterate_add_apply] at hS
  have hM:=iterate_mem_phase_mod G hw (n-i.val+j)
  have h0:(n-i.val+j)%n=0:=by
    by_contra h
    exact disjoint_left.1 (G.nonvalue _ (Nat.pos_of_ne_zero h) (Nat.mod_lt _ G.pos)) hM hS
  have hEq:(n-i.val+j)≡(n-i.val+i.val) [MOD n]:=by
    unfold Nat.ModEq
    rw[h0,Nat.sub_add_cancel i.isLt.le,Nat.mod_self]
  have hEq':j≡i.val [MOD n]:=Nat.ModEq.add_left_cancel' (n-i.val) hEq
  have he:j%n=i.val:=by
    unfold Nat.ModEq at hEq'
    exact hEq'.trans (Nat.mod_eq_of_lt i.isLt)
  have hJ:=iterate_mem_phase_mod G hw j
  simpa only [he] using hJ

/-- Genuine degree-general WvB tree theorem. For each selected residue
the actual tree meets its strip only in the true petal, retains all
phase petals in E, and retains all fat parts avoiding selected
strips, with no abstract sector-deletion or invariance premise. -/
theorem actual_DL_selected_strip_tree (hc:c∈multibrotSet d)(G:Level (n:=n) hd c y A B K)
    {m i₀:ℕ}(_hm:0<m)(_hmn:m∣n){E:Set ℂ}(hE:IsCompact E)(hEc:IsConnected E)
    (hEf:IsPreconnected Eᶜ)(hEK:E⊆filledJuliaSet d c)
    (hEM:MapsTo ((criticalIter d c)^[m]) E E)
    (hAnchor:(E∩((criticalIter d c)^[i₀] ''K)).Nonempty):
    let T:=Tree G m i₀ E
    IsCompact T∧IsConnected T∧IsPreconnected Tᶜ∧MapsTo ((criticalIter d c)^[m]) T T∧
      (∀i:Fin n,i.val%m=i₀%m → T∩G.W i⊆((criticalIter d c)^[i.val] ''K))∧
      (∀j:ℕ,((criticalIter d c)^[j] ''K)∩E⊆T)∧
      (∀ C⊆E,(∀k:ℕ,∀i:Fin n,i.val%m=i₀%m→Disjoint ((criticalIter d c)^[k*m] ''C) (G.W i))→C⊆T):=by
  classical
  let f:=criticalIter d c
  let M:=G.M (base G)
  let T:=Tree G m i₀ E
  let L:(Fin d×ℕ×ℤ)→ℝ:=fun j=>(M.R j.1+(j.2.2:ℝ))/(d:ℝ)^j.2.1
  let R:(Fin d×ℕ×ℤ)→ℝ:=fun j=>(M.L j.1+1+(j.2.2:ℝ))/(d:ℝ)^j.2.1
  let P:(Fin d×ℕ×ℤ)→ℂ→Prop:=fun v x=>
    L v∈landingAngles d hd c x∧R v∈landingAngles d hd c x∧
    ∃k:ℕ,∃i:Fin n,i.val%m=i₀%m∧
      inside hd c x (L v) (R v)∩filledJuliaSet d c⊆
        (f^[k*m])⁻¹'(G.W i\(f^[i.val] ''K))
  let I:Type:={j:Fin d×ℕ×ℤ//∃x,P j x}
  choose x hx using fun j:I=>j.prop
  let V:I→Set ℂ:=fun j=>inside hd c (x j) (L j.val) (R j.val)
  have hAngles(j:I):L j.val<R j.val∧R j.val<L j.val+1:=by
    dsimp[L,R]
    have hPos:0<(d:ℝ)^j.val.2.1:=by positivity
    have hOne:1≤(d:ℝ)^j.val.2.1:=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
    constructor
    · apply (div_lt_div_iff_of_pos_right hPos).2
      linarith [(M.pair_gap j.val.1).2]
    · have he:(M.L j.val.1+1+(j.val.2.2:ℝ))/(d:ℝ)^j.val.2.1-
          (M.R j.val.1+(j.val.2.2:ℝ))/(d:ℝ)^j.val.2.1=(M.L j.val.1+1-M.R j.val.1)/(d:ℝ)^j.val.2.1:=by ring
      linarith [he,(div_lt_one hPos).2 (show M.L j.val.1+1-M.R j.val.1<(d:ℝ)^j.val.2.1 by
        linarith[(M.pair_gap j.val.1).1.2.2.1])]
  have hFacts(j:I):=actual_sector_pruning_geometry hd hc (hAngles j).1 (hAngles j).2 (hx j).1 (hx j).2.1 hEK
  have hTE:T=E\⋃j:I,V j:=by
    ext z;constructor
    · intro hz
      refine ⟨hz.1,?_⟩
      intro he
      obtain ⟨j,hj⟩:=mem_iUnion.1 he
      obtain ⟨k,i,hi,hs⟩:=(hx j).2.2
      exact hz.2 k i hi (hs ⟨hj,hEK hz.1⟩)
    · intro hz
      refine ⟨hz.1,?_⟩
      intro k i hi h
      obtain ⟨j,t,l,w,hL,hR,hw,hSub⟩:=actual_bad_point_lift hc G (k:=k) (m:=m) (hEK hz.1) h
      let J:I:=⟨(j,t,l),⟨w,hL,hR,k,i,hi,hSub⟩⟩
      have he:x J=w:=tendsto_nhds_unique (hx J).1 hL
      refine hz.2 (mem_iUnion.2 ⟨J,?_⟩)
      simpa only [V,J,he,L,R] using hw
  have hAll:∀j:ℕ,(f^[j] ''K)∩E⊆T:=by
    intro j z hz
    obtain ⟨w,hw,rfl⟩:=hz.1
    refine ⟨hz.2,?_⟩
    intro k i hi h
    have hh:=h.1
    rw[←iterate_add_apply] at hh
    have he:=actual_phase_strip_membership G i (k*m+j) hw hh
    exact h.2 (by simpa only [iterate_add_apply] using he)
  obtain ⟨e,he,heK⟩:=hAnchor
  have heT:=hAll i₀ ⟨heK,he⟩
  have he':e∈E\⋃j:I,V j:=hTE ▸ heT
  obtain ⟨hC,hCon,hFull⟩:=remove I E V e hE hEc hEf he
    (fun j=>(hFacts j).1) (fun j=>(hFacts j).2.1)
    (fun j=>(hFacts j).2.2.1) (fun j=>(hFacts j).2.2.2)
    (fun j hj=>he'.2 (mem_iUnion.2 ⟨j,hj⟩))
  change IsCompact T∧IsConnected T∧IsPreconnected Tᶜ∧MapsTo (f^[m]) T T∧
    (∀i:Fin n,i.val%m=i₀%m → T∩G.W i⊆f^[i.val] ''K)∧
    (∀j:ℕ,(f^[j] ''K)∩E⊆T)∧_
  refine ⟨hTE.symm ▸ hC,hTE.symm ▸ hCon,hTE.symm ▸ hFull,?_,?_,hAll,?_⟩
  · intro z hz
    refine ⟨hEM hz.1,?_⟩
    intro k i hi h
    change f^[k*m] (f^[m] z)∈_ at h
    rw[←iterate_add_apply,←Nat.succ_mul] at h
    exact hz.2 (k+1) i hi h
  · intro i hi z hz
    by_contra h
    exact hz.1.2 0 i hi (by simpa only [Nat.zero_mul,iterate_zero,id_eq] using (show z∈G.W i\(f^[i.val] ''K) from ⟨hz.2,h⟩))
  · intro C hCE h z hz
    refine ⟨hCE hz,?_⟩
    intro k i hi he
    exact disjoint_left.1 (h k i hi) (mem_image_of_mem _ hz) he.1

end GeneralMultibrot.ActualDLActualTree
