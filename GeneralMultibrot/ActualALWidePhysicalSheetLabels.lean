/- Obtain the actual two compact fine end labels of every
selected wide horizontal trim sheet by properness of the
genuine whole filled return and the exact physical inverse
palette. Same D, same A.Q, same forward and reversed middle
lines; no separately assigned geometric end or local count.
Source-only recovery. -/
module
public import GeneralMultibrot.ActualALWideSheetEndCensus
public import GeneralMultibrot.ActualALSheetApproachLabel
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory unitInterval
open scoped Classical ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualALWideSheetAtlas GeneralMultibrot.ActualALWideSheetMiddleLines
open GeneralMultibrot.ActualALWideSheetEndCensus GeneralMultibrot.ActualALGivenSheetEndCount
open GeneralMultibrot.ActualFinePeripheralSheetCensus GeneralMultibrot.ActualALSheetApproachLabel
namespace GeneralMultibrot.ActualALWidePhysicalSheetLabels
set_option autoImplicit false
set_option maxHeartbeats 2900000

variable {p m n e:ℕ}{X Y:Set ℂ}{N:Option (Fin p)→Filter ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable {H:Sys Y N P h}(a:Fin m→Arc P h)(D:MeasuredCanonicalFamily H a)
variable (M:∀i,FullMarkedFlower H (a i))(hSame:∀i,D.R i=(M i).M.R)
variable (Wset:Finset (Fin m))(hw:∀i:Wset,5<(M i.val).M.R.W)
variable {F:ℂ→ℂ}(A:WideSheetFamily (X:=X) (F:=F) (e:=e) a M Wset)
variable (Mid:∀i:Wset,MiddleLines (M i.val))
variable (K:Fin n→Set ℂ)(K':Fin p→Set ℂ)(phase:Fin n→Fin p)
variable {Dₛ Dₜ:Set ℂ}(hDs:IsOpen Dₛ)(hDt:IsOpen Dₜ)(hX:X⊆Dₛ)
variable (FM:MapsTo F Dₛ Dₜ)(hProp:IsProperMap FM.restrict)
variable (hK:∀i,IsCompact (K i))(hKD:∀i,K i⊆Dₛ)(hDis:Pairwise (Disjoint on K))
variable (hK'D:∀i,K' i⊆Dₜ)(hN:∀i,N (some i)=𝓝ˢ (K' i))
variable (hPre:∀i:Fin p,Dₛ∩F⁻¹'(K' i)⊆⋃l:{l:Fin n//phase l=i},K l.val)
local notation "Jsh"=>Wset×Fin e

lemma actual_nhdsGT_small_interval {E:Set ℝ}(hE:E∈𝓝[>] (0:ℝ)):
    ∃δ>0,Ioo (0:ℝ) δ⊆E:=by
  obtain ⟨O,hO,hE'⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hE
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.mp hO
  refine ⟨r,hr,fun t ht=>hE' ⟨hR ?_,ht.1⟩⟩
  simpa[Real.dist_eq,abs_of_pos ht.1] using ht.2

include D hSame hw hDs hDt hX FM hProp hK hKD hDis hK'D hN hPre

/-- Compact-hole label at the chosen near or far end of a true
analytic sheet. Reverse the identical physical middle line
for the far end. The target compact approach is deduced from
the SAME measured D.start / D.finish, shifted by its true
width-one trim margin. -/
theorem actual_wide_single_sheet_label (j:Wset)(l:Fin e)(rev:Bool)
    {i:Fin p}(he:(if rev then (a j.val).f else (a j.val).e)=some i):
    ∃z:Fin n,phase z=i∧
      approaches (K:=K z) (chosenVertical (A.Q j) (lc a M Wset A j)
        (if rev then (Mid j).v₁ else (Mid j).v₀) l):=by
  classical
  let r:ℝ:=(M j.val).M.R.W/2
  have hx:r-1∈Ioo 0 (D.X j.val):=by
    rw[D.width_eq,hSame,max_eq_right (by linarith[hw j])]
    dsimp[r]
    exact ⟨by linarith[hw j],by linarith[hw j]⟩
  have hr:r∈Ioo 1 ((M j.val).M.R.W-1):=⟨by dsimp[r];linarith[hw j],by dsimp[r];linarith[hw j]⟩
  let v:ℝ→ℝ:=fun t=>if rev then 1-t else t
  let z:ℝ→ℂ:=fun t=>(r:ℂ)+((v t:ℝ):ℂ)*Complex.I
  let g:ℝ→ℂ:=A.Q j l∘z
  have hv:MapsTo v (Ioo (0:ℝ) 1) (Ioo 0 1):=by
    intro t ht
    cases rev
    · exact ht
    · exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have hZ:MapsTo z (Ioo (0:ℝ) 1) (trim M Wset j):=by
    intro t ht
    have h:=hv ht
    simpa[z,trim,Complex.mem_reProdIm] using And.intro hr h
  have hzc:Continuous z:=by
    unfold z v
    cases rev <;> simp only[Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have gc:ContinuousOn g (Ioo 0 1):=(A.trimLift j l).1.continuousOn.comp hzc.continuousOn hZ
  have gm:MapsTo g (Ioo 0 1) Dₛ:=((A.trimLift j l).2.1.comp hZ).mono_right hX
  have hTarget:∀O∈𝓝ˢ (K' i),∃δ>0,∀t∈Ioo (0:ℝ) δ,F (g t)∈O:=by
    intro O hO
    have hEv:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),D.q j.val (((r-1:ℝ):ℂ)+((v t:ℝ):ℂ)*Complex.I)∈O:=by
      cases rev
      · have hE:(a j.val).e=some i:=he
        have hO':O∈N ((a j.val).e):=by rw[hE,hN];exact hO
        simpa[v] using D.start j.val (r-1) hx O hO'
      · have hE:(a j.val).f=some i:=he
        have hO':O∈N ((a j.val).f):=by rw[hE,hN];exact hO
        have hV:Tendsto (fun t:ℝ=>1-t) (𝓝[>] (0:ℝ)) (𝓝[<] (1:ℝ)):=by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
          · simpa using ((show Continuous (fun t:ℝ=>1-t) by fun_prop).continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht
            exact sub_lt_self _ ht
        simpa[v] using hV.eventually (D.finish j.val (r-1) hx O hO')
    have hEv':∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),F (g t)∈O:=by
      filter_upwards [hEv,Ioo_mem_nhdsGT one_pos] with t ht ht'
      rw[show F (g t)=ActualALWideSheetAtlas.k a M Wset j (z t) from (A.trimLift j l).2.2.2 _ (hZ ht')]
      have heq:ActualALWideSheetAtlas.k a M Wset j (z t)=D.q j.val (((r-1:ℝ):ℂ)+((v t:ℝ):ℂ)*Complex.I):=by
        rw[D.chart_eq,hSame]
        unfold ActualALWideSheetAtlas.k z
        apply congrArg ((P (a j.val).e) ∘ (M j.val).M.R.Φ)
        push_cast
        ring
      rwa[heq]
    obtain ⟨δ,hδ,hLow⟩:=actual_nhdsGT_small_interval hEv'
    exact ⟨δ,hδ,fun t ht=>hLow ht⟩
  obtain ⟨z',hz'⟩:=actual_sheet_approach_label
    (K:=fun z':{z:Fin n//phase z=i}=>K z'.val)
    (fun z'=>hK z'.val) (fun z'=>hKD z'.val)
    (fun v w hn=>hDis (fun he=>hn (Subtype.ext he))) hDs hDt FM hProp (hK'D i) (hPre i) g gc gm hTarget
  refine ⟨z'.val,z'.2,?_⟩
  intro O hO
  obtain ⟨δ,hδ,hLow⟩:=hz' O hO
  refine ⟨δ,hδ,?_⟩
  intro t ht
  have hval:((if rev then (Mid j).v₁ else (Mid j).v₀) t:ℂ)=z (t.1:ℝ):=by
    cases rev
    · simpa[z,v,r] using (Mid j).coord₀ t
    · simpa[z,v,r] using (Mid j).coord₁ t
  change A.Q j l ((if rev then (Mid j).v₁ else (Mid j).v₀) t)∈O
  rw[hval]
  exact hLow _ ⟨t.2.1,ht⟩

/-- Actual low and high labels for the very same physical sheet
atlas. Their complete compact approaches, together with actual
marked local degree, produce the verified auxiliary counting
input without a stipulated abstract assignment of labels. -/
theorem actual_wide_sheet_labels
    (hHoriz:∀j:Wset,(a j.val).e≠none∧(a j.val).f≠none):
    Nonempty (SheetEndLabels a M Wset A Mid K phase):=by
  classical
  have hLow(j:Jsh):∃z:Fin n,(a j.1.val).e=some (phase z)∧
      approaches (K:=K z) (chosenVertical (A.Q j.1) (lc a M Wset A j.1) (Mid j.1).v₀ j.2):=by
    obtain ⟨i,hi⟩:=Option.ne_none_iff_exists'.1 (hHoriz j.1).1
    obtain ⟨z,hz,hApp⟩:=actual_wide_single_sheet_label a D M hSame Wset hw A Mid K K' phase hDs hDt hX FM hProp
      hK hKD hDis hK'D hN hPre j.1 j.2 false hi
    exact ⟨z,hi.trans (congrArg some hz).symm,hApp⟩
  have hHigh(j:Jsh):∃z:Fin n,(a j.1.val).f=some (phase z)∧
      approaches (K:=K z) (chosenVertical (A.Q j.1) (lc a M Wset A j.1) (Mid j.1).v₁ j.2):=by
    obtain ⟨i,hi⟩:=Option.ne_none_iff_exists'.1 (hHoriz j.1).2
    obtain ⟨z,hz,hApp⟩:=actual_wide_single_sheet_label a D M hSame Wset hw A Mid K K' phase hDs hDt hX FM hProp
      hK hKD hDis hK'D hN hPre j.1 j.2 true hi
    exact ⟨z,hi.trans (congrArg some hz).symm,hApp⟩
  choose lo hLo hL using hLow
  choose hi hHi hH using hHigh
  exact ⟨⟨lo,hi,hLo,hHi,hL,hH⟩⟩

end GeneralMultibrot.ActualALWidePhysicalSheetLabels
