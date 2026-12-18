import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step168 : Fast.pass 0 12 17 = true := by decide +kernel
private theorem step169 : Fast.pass 0 12 18 = true := by decide +kernel
private theorem step170 : Fast.pass 0 19 12 = true := by decide +kernel
private theorem step171 : Fast.pass 0 12 20 = true := by decide +kernel
private theorem step172 : Fast.pass 0 12 21 = true := by decide +kernel
private theorem step173 : Fast.pass 0 14 13 = true := by decide +kernel
private theorem step174 : Fast.pass 0 15 13 = true := by decide +kernel
private theorem step175 : Fast.pass 0 16 13 = true := by decide +kernel
private theorem step176 : Fast.pass 0 13 17 = true := by decide +kernel
private theorem step177 : Fast.pass 0 13 18 = true := by decide +kernel
private theorem step178 : Fast.pass 0 19 13 = true := by decide +kernel
private theorem step179 : Fast.pass 0 13 20 = true := by decide +kernel
private theorem step180 : Fast.pass 0 13 21 = true := by decide +kernel
private theorem step181 : Fast.pass 0 14 15 = true := by decide +kernel
private theorem step182 : Fast.pass 0 14 16 = true := by decide +kernel
private theorem step183 : Fast.pass 0 14 17 = true := by decide +kernel
private theorem step184 : Fast.pass 0 14 18 = true := by decide +kernel
private theorem step185 : Fast.pass 0 14 19 = true := by decide +kernel
private theorem step186 : Fast.pass 0 14 20 = true := by decide +kernel
private theorem step187 : Fast.pass 0 14 21 = true := by decide +kernel
private theorem step188 : Fast.pass 0 16 15 = true := by decide +kernel
private theorem step189 : Fast.pass 17 15 0 = true := by decide +kernel
private theorem step190 : Fast.pass 0 15 18 = true := by decide +kernel
private theorem step191 : Fast.pass 0 19 15 = true := by decide +kernel
private theorem step192 : Fast.pass 0 15 20 = true := by decide +kernel
private theorem step193 : Fast.pass 0 15 21 = true := by decide +kernel
private theorem step194 : Fast.pass 0 16 17 = true := by decide +kernel
private theorem step195 : Fast.pass 0 16 18 = true := by decide +kernel

theorem run06 : Run 168 28 :=
  fun k => by
    fin_cases k
    · exact step168
    · exact step169
    · exact step170
    · exact step171
    · exact step172
    · exact step173
    · exact step174
    · exact step175
    · exact step176
    · exact step177
    · exact step178
    · exact step179
    · exact step180
    · exact step181
    · exact step182
    · exact step183
    · exact step184
    · exact step185
    · exact step186
    · exact step187
    · exact step188
    · exact step189
    · exact step190
    · exact step191
    · exact step192
    · exact step193
    · exact step194
    · exact step195

end T22.Labelled.Fold
