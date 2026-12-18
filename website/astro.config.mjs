import { defineConfig } from 'astro/config';
import starlight from '@astrojs/starlight';
import navigation from './navigation.json' with { type: 'json' };

export default defineConfig({
  site: 'https://peigongdsd.github.io',
  base: '/gate',
  integrations: [starlight({
    title: 'Gate',
    expressiveCode: { defaultProps: { wrap: true } },
    customCss: ['./src/theme.css'],
    social: [{ icon: 'github', label: 'GitHub', href: 'https://github.com/peigongdsd/gate' }],
    sidebar: [
      { label: 'Overview', items: [
        { slug: '', label: 'Introduction' }, 'overview/architecture',
        'overview/installation', 'overview/compatibility',
      ] },
      { label: 'Configuration', items: navigation },
      { label: 'Guides', items: ['guides/dashboard'] },
    ],
  })],
});
